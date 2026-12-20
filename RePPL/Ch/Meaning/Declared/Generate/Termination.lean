module

public import RePPL.Ch.Meaning.Declared.Generate.Bounds
public import Probability.QuasiBorel.SFinite.Deficit
public import Probability.Analysis.Subcritical
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Termination

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Safe.Meaning Meaning.Space.Types SFinite
open Probability.Real (ENNReal)

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
  (seed : Syntax.Type.Ty)

noncomputable def childCount :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      Hom (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))) weightSpace
  | _, .nil => Ty.emptyHom
  | kids :: _, .cons _ .nil => Hom.constant _ weightSpace (ENNReal.natural kids.length)
  | kids :: _, .cons _ (.cons next rest) =>
      Space.copair (Hom.constant _ weightSpace (ENNReal.natural kids.length))
        (childCount (.cons next rest))

def ClosedSorts (allowed : Nat → Prop) : Prop :=
  ∀ sort, allowed sort → ∀ kids ∈ children.ctors sort, ∀ child ∈ kids, allowed child

@[trust_claim] theorem kids_deficit (allowed : Nat → Prop) (bound : ENNReal)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (familyBound : MassBound family)
    (smaller : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (ENNReal.sub ENNReal.one
              (mass _ ((Semantic.child fields seed sort).operator family initial)))
            bound) :
    (head : Nat) →
      (rest : List Nat) →
      (valid : ∀ child ∈ head :: rest, allowed child) →
      (initial : (space (Syntax.Type.Ty.children (fun _ => seed) head rest)).Carrier) →
      ENNReal.le
        (ENNReal.sub ENNReal.one
          (mass _ ((Semantic.kids fields seed head rest).operator family initial)))
        (ENNReal.mul (ENNReal.natural (head :: rest).length) bound)
  | head, [], valid, initial => by
      change ENNReal.le (ENNReal.sub ENNReal.one
        (mass _ ((Semantic.child fields seed head).operator family initial))) (ENNReal.mul (ENNReal.natural 1) bound)
      rw [ENNReal.natural_one, ENNReal.one_mul]
      exact smaller head (valid head (by simp)) initial
  | head, next :: rest, valid, initial => by
      rw [Semantic.kids, PositiveMap.product_operator, mass_product]
      have firstBound := SFinite.Tree.child_mass (Fields.signatureFields fields)
        (fun _ => space seed) family familyBound head initial.1
      have total := ENNReal.le_trans (product_deficit_le firstBound)
        (ENNReal.add_le_add (smaller head (valid head
              (by simp)) initial.1)
          (kids_deficit allowed bound family familyBound smaller next rest
            (fun child member => valid child (List.mem_cons_of_mem _ member)) initial.2))
      have sum : ENNReal.add bound (ENNReal.mul (ENNReal.natural (next :: rest).length) bound) =
          ENNReal.mul (ENNReal.natural (head :: next :: rest).length) bound := by
        rw [show (head :: next :: rest).length = 1 + (next :: rest).length by simp [Nat.add_comm],
          ENNReal.natural_add, ENNReal.mul_comm (ENNReal.add _ _) bound, ENNReal.mul_add,
          ENNReal.natural_one, ENNReal.mul_one, ENNReal.mul_comm bound]
      exact sum ▸ total

@[trust_claim] theorem part_deficit (allowed : Nat → Prop) (bound : ENNReal)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (familyBound : MassBound family)
    (smaller : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (ENNReal.sub ENNReal.one
              (mass _ ((Semantic.child fields seed sort).operator family initial)))
            bound)
    (field : Syntax.Type.Ty) :
    (children' : List Nat) →
      (valid : ∀ child ∈ children', allowed child) →
      (initial : (space (Syntax.Type.Ty.part (fun _ => seed) children' field)).Carrier) →
      ENNReal.le
        (ENNReal.sub ENNReal.one
          (mass _ ((Semantic.part fields seed field children').operator family initial)))
        (ENNReal.mul (ENNReal.natural children'.length) bound)
  | [], _, initial => by
      change ENNReal.le (ENNReal.sub ENNReal.one (mass _ (pure _ initial))) _
      rw [mass_pure, ENNReal.sub_self, List.length_nil, ENNReal.natural_zero, ENNReal.zero_mul]
      exact ENNReal.le_refl _
  | head :: rest, valid, initial => by
      rw [Semantic.part, PositiveMap.product_operator, mass_product]
      change ENNReal.le (ENNReal.sub ENNReal.one (ENNReal.mul (mass _ (pure _ initial.1)) _)) _
      rw [mass_pure, ENNReal.one_mul]
      exact kids_deficit fields seed allowed bound family familyBound smaller head rest valid
        initial.2

@[trust_claim] theorem layer_deficit (allowed : Nat → Prop) (bound : ENNReal)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (familyBound : MassBound family)
    (smaller : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (ENNReal.sub ENNReal.one
              (mass _ ((Semantic.child fields seed sort).operator family initial)))
            bound) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (valid : ∀ kids ∈ ctors, ∀ child ∈ kids, allowed child) →
      (initial : (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))).Carrier) →
      ENNReal.le
        (ENNReal.sub ENNReal.one
          (mass _ ((Semantic.layer fields seed list).operator family initial)))
        (ENNReal.mul (childCount seed list initial) bound)
  | _, .nil, _, initial => initial.1.elim0
  | kids :: _, .cons field .nil, valid, initial =>
      part_deficit fields seed allowed bound family familyBound smaller field kids
        (valid kids (by simp)) initial
  | kids :: laterKids :: _, .cons field (.cons next rest), valid, initial => by
      change Sum (space (Syntax.Type.Ty.part (fun _ => seed) kids field)).Carrier
        (space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons (children := laterKids) next rest).parts (fun _ => seed)))).Carrier at initial
      cases initial with
      | inl initial =>
          change ENNReal.le (ENNReal.sub ENNReal.one (mass _ (SFinite.map (Space.inl _ _) _))) _
          rw [mass_map]
          exact part_deficit fields seed allowed bound family familyBound smaller field kids
            (valid kids (by simp)) initial
      | inr initial =>
          change ENNReal.le (ENNReal.sub ENNReal.one (mass _ (SFinite.map (Space.inr _ _) _))) _
          rw [mass_map]
          exact layer_deficit allowed bound family familyBound smaller (.cons next rest)
            (fun kids member => valid kids (List.mem_cons_of_mem _ member)) initial

noncomputable def expectedChildren (coalgebra : Semantic.Coalgebra fields seed) (sort : Nat)
    (initial : (space seed).Carrier) : ENNReal :=
  Measure.lintegral (coalgebra sort initial).val (childCount seed (fields.at sort))

@[trust_claim] theorem step_deficit (allowed : Nat → Prop)
    (closed : ClosedSorts (children := children) allowed)
    (coalgebra : Semantic.Coalgebra fields seed)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial, Probability.Measure.Measure.IsProbability (coalgebra sort initial).val)
    (factor bound : ENNReal)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial, ENNReal.le (expectedChildren fields seed coalgebra sort initial) factor)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (familyBound : MassBound family)
    (smaller : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (ENNReal.sub ENNReal.one
              (mass _ ((Semantic.child fields seed sort).operator family initial)))
            bound)
    (sort : Nat) (valid : allowed sort) (initial : (space seed).Carrier) :
    ENNReal.le
      (ENNReal.sub ENNReal.one
        (mass _
          ((Semantic.child fields seed sort).operator
            ((Semantic.operator fields seed coalgebra).operator family) initial)))
      (ENNReal.mul bound factor) := by
  rw [Semantic.child_step, mass_map]
  refine ENNReal.le_trans
    (bind_deficit_le_integral (coalgebra sort initial) (normalized sort valid initial)
      ((Semantic.layer fields seed (fields.at sort)).operator family))
    ?_
  refine ENNReal.le_trans
    (Measure.lintegral_mono (coalgebra sort initial).val
      (layer_deficit fields seed allowed bound family familyBound smaller (fields.at sort)
        (closed sort valid)))
    ?_
  have counted : Measure.lintegral (coalgebra sort initial).val
        (fun value => ENNReal.mul (childCount seed (fields.at sort) value) bound) =
      ENNReal.mul bound (expectedChildren fields seed coalgebra sort initial) := by
    have swapped : (fun value => ENNReal.mul (childCount seed (fields.at sort) value) bound) =
        (fun value => ENNReal.mul bound (childCount seed (fields.at sort) value)) := funext fun _ =>
      ENNReal.mul_comm _ _
    rw [swapped,
      Measure.lintegral_smul _ bound (weight_measurable (childCount seed (fields.at sort)))]
    rfl
  rw [counted]
  exact ENNReal.mul_le_mul_left (expected sort valid initial) bound

@[trust_claim] theorem unroll_deficit (allowed : Nat → Prop)
    (closed : ClosedSorts (children := children) allowed)
    (coalgebra : Semantic.Coalgebra fields seed) (bounded : ∀ sort, MassBound (coalgebra sort))
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial, Probability.Measure.Measure.IsProbability (coalgebra sort initial).val)
    (factor : ENNReal)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial, ENNReal.le (expectedChildren fields seed coalgebra sort initial) factor) :
    (fuel : Nat) →
      (sort : Nat) →
      allowed sort →
      (initial : (space seed).Carrier) →
      ENNReal.le
        (ENNReal.sub ENNReal.one
          (mass _
            ((Semantic.child fields seed sort).operator
              (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel) initial)))
        (ENNReal.pow factor fuel)
  | 0, sort, _, initial => by
      rw [SFinite.unroll, Semantic.child_zero, mass_zero, ENNReal.sub_zero, ENNReal.pow_zero]
      exact ENNReal.le_refl _
  | fuel + 1, sort, valid, initial => by
      have step := step_deficit fields seed allowed closed coalgebra normalized factor
        (ENNReal.pow factor fuel) expected
        (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel)
        (unroll_mass_le_one _ (Semantic.preserves_mass fields seed coalgebra bounded) fuel)
        (unroll_deficit allowed closed coalgebra bounded normalized factor expected fuel) sort valid
        initial
      refine ENNReal.le_trans step ?_
      rw [ENNReal.pow_succ, ENNReal.mul_comm]
      exact ENNReal.le_refl _

@[trust_claim] theorem least_probability (allowed : Nat → Prop)
    (closed : ClosedSorts (children := children) allowed)
    (coalgebra : Semantic.Coalgebra fields seed) (bounded : ∀ sort, MassBound (coalgebra sort))
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial, Probability.Measure.Measure.IsProbability (coalgebra sort initial).val)
    (factor : ENNReal) (subcritical : ENNReal.lt factor ENNReal.one)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial, ENNReal.le (expectedChildren fields seed coalgebra sort initial) factor)
    (sort : Nat) (valid : allowed sort) (initial : (space seed).Carrier) :
    Probability.Measure.Measure.IsProbability (((Semantic.child fields seed sort).operator
      (least (Semantic.operator fields seed coalgebra)) initial).val) := by
  let masses := fun fuel =>
    mass (space (.data children fields sort))
      ((Semantic.child fields seed sort).operator
        (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel) initial)
  have boundedMass : ∀ fuel, ENNReal.le (masses fuel) ENNReal.one := fun fuel =>
    SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) _
      (unroll_mass_le_one _ (Semantic.preserves_mass fields seed coalgebra bounded) fuel) sort
      initial
  have vanishing : ENNReal.iInf (fun fuel => ENNReal.sub ENNReal.one (masses fuel)) =
      ENNReal.zero := by
    apply ENNReal.le_zero_iff.mp
    rw [← ENNReal.iInf_pow_eq_zero subcritical]
    exact ENNReal.iInf_mono fun fuel =>
      unroll_deficit fields seed allowed closed coalgebra bounded normalized factor expected fuel
        sort valid initial
  have complete := Analysis.Subcritical.completes boundedMass vanishing
  have limit : mass (space (.data children fields sort))
        ((Semantic.child fields seed sort).operator
          (least (Semantic.operator fields seed coalgebra)) initial) = ENNReal.iSup masses := by
    change (((Semantic.child fields seed sort).operator (least (Semantic.operator fields seed coalgebra)) initial).val Measure.Set.univ) = _
    unfold least
    rw [(Semantic.child fields seed sort).continuous _ initial Measure.Set.univ
        (space (.data children fields sort)).toMeasurable.univ]
    apply congrArg ENNReal.iSup
    funext fuel
    dsimp only [masses]
    rw [unroll_eq_prefix]
    rfl
  exact ⟨limit.trans complete⟩

@[trust_claim] theorem generateWithin_deficit {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) (allowed : Nat → Prop)
    (closed : ClosedSorts (children := children) allowed)
    (bounded : ∀ sort, MassBound (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort))
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability
            (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val)
    (factor : ENNReal)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (expectedChildren fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input)
              sort initial)
            factor)
    (fuel sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ) :
    ENNReal.le
      (ENNReal.sub ENNReal.one
        (mass _
          (meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
            (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe)
            input)))
      (ENNReal.pow factor fuel) := by
  rw [Unfolding.generateWithin_reads fuel coalgebra coalgebraSafe sort initial initialSafe input]
  exact unroll_deficit fields seed allowed closed
    (Unfolding.readCoalgebra coalgebra coalgebraSafe input) bounded normalized factor expected fuel
    sort valid _

@[trust_claim] theorem generate_probability {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) (allowed : Nat → Prop)
    (closed : ClosedSorts (children := children) allowed)
    (bounded : ∀ sort, MassBound (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort))
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability
            (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val)
    (factor : ENNReal) (subcritical : ENNReal.lt factor ENNReal.one)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (expectedChildren fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input)
              sort initial)
            factor)
    (sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ) :
    Probability.Measure.Measure.IsProbability
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input).val :=
  least_probability fields seed allowed closed
    (Unfolding.readCoalgebra coalgebra coalgebraSafe input) bounded normalized factor subcritical
    expected sort valid _

noncomputable def probabilityLaw {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier)
    (normalized : Probability.Measure.Measure.IsProbability
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input).val) :
    Probability.Law (space (.data children fields sort)) :=
  SFinite.Normalized.toProbability
    ⟨Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input, normalized⟩

@[trust_claim] theorem probabilityLaw_val {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier)
    (normalized : Probability.Measure.Measure.IsProbability
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input).val) :
    (probabilityLaw fields seed coalgebra coalgebraSafe sort initial initialSafe input
        normalized).val.val =
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input).val :=
  rfl

end RePPL.Ch.Meaning.Declared.Generate.Termination
