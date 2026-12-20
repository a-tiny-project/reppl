module

public import RePPL.Ch.Meaning.Declared.Generate.Survival
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Ranking

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Safe.Meaning Meaning.Space.Types SFinite
open Probability.Real (ENNReal)

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
  (seed : Syntax.Type.Ty)

noncomputable def kidsAll (holds : Nat → (space seed).Carrier → Prop) :
    (head : Nat) →
      (rest : List Nat) →
      (space (Syntax.Type.Ty.children (fun _ => seed) head rest)).Carrier →
      Prop
  | head, [], value => holds head value
  | head, next :: rest, value => holds head value.1 ∧ kidsAll holds next rest value.2

noncomputable def partAll (holds : Nat → (space seed).Carrier → Prop) (field : Syntax.Type.Ty) :
    (kids : List Nat) → (space (Syntax.Type.Ty.part (fun _ => seed) kids field)).Carrier → Prop
  | [], _ => True
  | head :: rest, value => kidsAll seed holds head rest value.2

noncomputable def layerAll (holds : Nat → (space seed).Carrier → Prop) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))).Carrier →
      Prop
  | _, .nil, _ => True
  | _ :: _, .cons field .nil, value => partAll seed holds field _ value
  | _ :: _, .cons field (.cons next rest), value =>
      match value with
      | .inl first => partAll seed holds field _ first
      | .inr later => layerAll holds (.cons next rest) later

@[trust_claim] theorem kids_probability (holds : Nat → (space seed).Carrier → Prop)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (normalized : ∀ sort initial,
      holds sort initial →
        Probability.Measure.Measure.IsProbability
          ((Semantic.child fields seed sort).operator family initial).val) :
    (head : Nat) →
      (rest : List Nat) →
      (initial : (space (Syntax.Type.Ty.children (fun _ => seed) head rest)).Carrier) →
      kidsAll seed holds head rest initial →
      Probability.Measure.Measure.IsProbability
        ((Semantic.kids fields seed head rest).operator family initial).val
  | head, [], initial, valid => normalized head initial valid
  | head, next :: rest, initial, valid => by
      constructor
      change mass _ ((Semantic.kids fields seed head (next :: rest)).operator family initial) = _
      rw [Semantic.kids, PositiveMap.product_operator, mass_product]
      change ENNReal.mul
        (((Semantic.child fields seed head).operator family initial.1).val Measure.Set.univ)
        (((Semantic.kids fields seed next rest).operator family initial.2).val Measure.Set.univ) = _
      rw [(normalized head initial.1 valid.1).univ_eq_one,
        (kids_probability holds family normalized next rest initial.2 valid.2).univ_eq_one,
        ENNReal.one_mul]

@[trust_claim] theorem part_probability (holds : Nat → (space seed).Carrier → Prop)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (normalized : ∀ sort initial,
      holds sort initial →
        Probability.Measure.Measure.IsProbability
          ((Semantic.child fields seed sort).operator family initial).val)
    (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      (initial : (space (Syntax.Type.Ty.part (fun _ => seed) kids field)).Carrier) →
      partAll seed holds field kids initial →
      Probability.Measure.Measure.IsProbability
        ((Semantic.part fields seed field kids).operator family initial).val
  | [], initial, _ => pure_probability _ initial
  | head :: rest, initial, valid => by
      constructor
      change mass _ ((Semantic.part fields seed field (head :: rest)).operator family initial) = _
      rw [Semantic.part, PositiveMap.product_operator, mass_product]
      change ENNReal.mul (mass _ (pure _ initial.1)) _ = _
      rw [mass_pure, ENNReal.one_mul]
      exact (kids_probability fields seed holds family normalized head rest initial.2
        valid).univ_eq_one

@[trust_claim] theorem layer_probability (holds : Nat → (space seed).Carrier → Prop)
    (family : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (normalized : ∀ sort initial,
      holds sort initial →
        Probability.Measure.Measure.IsProbability
          ((Semantic.child fields seed sort).operator family initial).val) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (initial : (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))).Carrier) →
      layerAll seed holds list initial →
      Probability.Measure.Measure.IsProbability
        ((Semantic.layer fields seed list).operator family initial).val
  | _, .nil, initial, _ => initial.1.elim0
  | kids :: _, .cons field .nil, initial, valid =>
      part_probability fields seed holds family normalized field kids initial valid
  | kids :: laterKids :: _, .cons field (.cons next rest), initial, valid => by
      change Sum (space (Syntax.Type.Ty.part (fun _ => seed) kids field)).Carrier
        (space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons (children := laterKids) next rest).parts (fun _ => seed)))).Carrier at initial
      cases initial with
      | inl initial =>
          exact (map_probability _ _).mpr
            (part_probability fields seed holds family normalized field kids initial valid)
      | inr initial =>
          exact (map_probability _ _).mpr
            (layer_probability holds family normalized (.cons next rest) initial valid)

@[trust_claim] theorem ranked_unroll_probability (coalgebra : Semantic.Coalgebra fields seed)
    (allowed : Nat → Prop) (rank : Nat → (space seed).Carrier → Nat)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial, Probability.Measure.Measure.IsProbability (coalgebra sort initial).val)
    (decreasing : ∀ sort,
      allowed sort →
        ∀ initial,
          (coalgebra sort initial).val.AE (layerAll seed
            (fun child next => allowed child ∧ rank child next < rank sort initial)
            (fields.at sort))) :
    (fuel sort : Nat) →
      allowed sort →
      (initial : (space seed).Carrier) →
      rank sort initial < fuel →
      Probability.Measure.Measure.IsProbability ((Semantic.child fields seed sort).operator
        (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel) initial).val
  | 0, _, _, _, bound => (Nat.not_lt_zero _ bound).elim
  | fuel + 1, sort, valid, initial, bound => by
      rw [SFinite.unroll, Semantic.child_step]
      apply (map_probability _ _).mpr
      constructor
      change mass _ (SFinite.bind (coalgebra sort initial)
        ((Semantic.layer fields seed (fields.at sort)).operator (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel))) = _
      rw [mass_bind]
      have almost : (coalgebra sort initial).val.AEEq
          (fun value =>
            mass _
              ((Semantic.layer fields seed (fields.at sort)).operator
                (SFinite.unroll (Semantic.operator fields seed coalgebra) fuel) value))
          (fun _ => ENNReal.one) := (decreasing sort valid initial).mono fun value here =>
        (layer_probability fields seed _ _
          (fun child next childValid =>
            ranked_unroll_probability coalgebra allowed rank normalized decreasing fuel child
              childValid.1 next (by omega))
          (fields.at sort) value here).univ_eq_one
      rw [Measure.lintegral_congr_ae almost, Measure.lintegral_const,
        (normalized sort valid initial).univ_eq_one, ENNReal.one_mul]

@[trust_claim] theorem ranked_least_probability (coalgebra : Semantic.Coalgebra fields seed)
    (bounded : ∀ sort, MassBound (coalgebra sort)) (allowed : Nat → Prop)
    (rank : Nat → (space seed).Carrier → Nat)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial, Probability.Measure.Measure.IsProbability (coalgebra sort initial).val)
    (decreasing : ∀ sort,
      allowed sort →
        ∀ initial,
          (coalgebra sort initial).val.AE (layerAll seed
            (fun child next => allowed child ∧ rank child next < rank sort initial)
            (fields.at sort)))
    (sort : Nat) (valid : allowed sort) (initial : (space seed).Carrier) :
    Probability.Measure.Measure.IsProbability ((Semantic.child fields seed sort).operator
      (least (Semantic.operator fields seed coalgebra)) initial).val := by
  constructor
  apply ENNReal.le_antisymm
  · exact SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) _
      (least_mass_le_one _ (Semantic.preserves_mass fields seed coalgebra bounded)) sort initial
  · have finite := ranked_unroll_probability fields seed coalgebra allowed rank normalized
      decreasing (rank sort initial + 1) sort valid initial (Nat.lt_succ_self _)
    rw [← finite.univ_eq_one]
    exact (Semantic.child fields seed sort).monotone _ _ (unroll_below_least _ _) initial _
      (space (.data children fields sort)).toMeasurable.univ

@[trust_claim] theorem generateWithin_ranked_probability {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) (allowed : Nat → Prop)
    (rank : Nat → (space seed).Carrier → Nat)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability
            (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val)
    (decreasing : ∀ sort,
      allowed sort →
        ∀ initial,
          (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val.AE (layerAll seed
            (fun child next => allowed child ∧ rank child next < rank sort initial)
            (fields.at sort)))
    (fuel sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ)
    (bound : rank sort (meaning initial initialSafe input) < fuel) :
    Probability.Measure.Measure.IsProbability (meaning
      (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
      (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe)
      input).val := by
  rw [Unfolding.generateWithin_reads fuel coalgebra coalgebraSafe sort initial initialSafe input]
  exact ranked_unroll_probability fields seed _ allowed rank normalized decreasing fuel sort valid _
    bound

@[trust_claim] theorem generate_ranked_probability {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier)
    (bounded : ∀ sort, MassBound (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort))
    (allowed : Nat → Prop) (rank : Nat → (space seed).Carrier → Nat)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability
            (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val)
    (decreasing : ∀ sort,
      allowed sort →
        ∀ initial,
          (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort initial).val.AE (layerAll seed
            (fun child next => allowed child ∧ rank child next < rank sort initial)
            (fields.at sort)))
    (sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ) :
    Probability.Measure.Measure.IsProbability
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input).val :=
  ranked_least_probability fields seed _ bounded allowed rank normalized decreasing sort valid _

@[trust_claim] theorem attemptWithin_none_zero {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) (allowed : Nat → Prop)
    (rank : Nat → (space seed).Carrier → Nat)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability (Unfolding.readCoalgebra coalgebra.accepted
            (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input sort initial).val)
    (decreasing : ∀ sort,
      allowed sort →
        ∀ initial,
          (Unfolding.readCoalgebra coalgebra.accepted
              (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input sort
              initial).val.AE
            (layerAll seed (fun child next => allowed child ∧ rank child next < rank sort initial)
              (fields.at sort)))
    (fuel sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ)
    (bound : rank sort (meaning initial initialSafe input) < fuel) :
    Survival.noneMass (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial)
        (AttemptSafe.attemptWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe)
        input = ENNReal.zero := by
  rw [Survival.noneMass_eq_deficit,
    AttemptCorrect.attemptWithin_correct fuel coalgebra coalgebraSafe sort initial initialSafe
      input]
  have total := generateWithin_ranked_probability fields seed coalgebra.accepted
    (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input allowed rank normalized
    decreasing fuel sort valid initial initialSafe bound
  change ENNReal.sub ENNReal.one ((meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra.accepted sort initial)
    (Safe.generateWithin_safe fuel coalgebra.accepted (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) sort initial initialSafe) input).val Measure.Set.univ) = _
  rw [total.univ_eq_one, ENNReal.sub_self]

end RePPL.Ch.Meaning.Declared.Generate.Ranking
