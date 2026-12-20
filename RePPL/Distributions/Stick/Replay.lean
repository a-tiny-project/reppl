module
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Laws
public import Probability.Measure.Stick.Atoms
public import Probability.QuasiBorel.SFinite.Scale

@[expose] public section

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

namespace RePPL.Distributions.Stick.Replay

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel

variable {context : Ctx} {element result : Ty}

def read (table : Val context (.arrow .nat element)) (keys : Val context (.list .nat)) :
    Val context (.list element) :=
  FirstOrder.Fold.map (ch% key ⊢ table key) keys

@[trust_claim] theorem read_safe {table : Val context (.arrow .nat element)}
    {keys : Val context (.list .nat)} (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) : Safe (read table keys) Measure.Set.univ :=
  Fold.map_safe (Safe.app (Safe.rename _ _ tableSafe) (Safe.var _)) keysSafe

@[trust_claim] theorem read_apply (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (read table keys) (read_safe tableSafe keysSafe) input =
      FirstOrder.List.encode (Measure.Stick.readAtoms
        (FirstOrder.List.decode (meaning keys keysSafe input))
        (meaning table tableSafe input)) := by
  refine (Fold.map_apply _ (Safe.app (Safe.rename _ _ tableSafe) (Safe.var _)) keysSafe input).trans
    ?_
  apply congrArg FirstOrder.List.encode
  apply congrArg (List.map · (FirstOrder.List.decode (meaning keys keysSafe input)))
  funext key
  rw [app_apply _ _ _ (Safe.rename _ _ tableSafe) (Safe.var _), var_apply]
  exact congrArg (fun tableValue => tableValue key)
    (rename_at table tableSafe (Renaming.weaken .nat) (Safe.rename _ _ tableSafe) (key, input) input
      (fun _ => rfl))

def step (effect : Code (element :: .nat :: context) .sfin .unit) :
    Code (element :: .nat :: context) .sfin .nat :=
  ch% index, value ⊢ do
    let scored ← effect
    lift (pure (index + 1))

@[trust_claim] theorem step_safe {effect : Code (element :: .nat :: context) .sfin .unit}
    (effectSafe : Safe effect Measure.Set.univ) : Safe (step effect) Measure.Set.univ :=
  Safe.bind effectSafe (Safe.lift (Safe.ret (Safe.binary _ (Safe.var _) (Safe.nat _))))

noncomputable def weight (effect : Code (element :: .nat :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (index : Nat) (value : (space element).Carrier) : Real.ENNReal :=
  SFinite.mass (space .unit) (meaning effect effectSafe (value, index, input))

@[trust_claim] theorem weight_score (likelihood : Val (element :: .nat :: context) (.real .nonneg))
    (likelihoodSafe : Safe likelihood Measure.Set.univ) (input : (environment context).Carrier)
    (index : Nat) (value : (space element).Carrier) :
    weight (.score likelihood) (Safe.score likelihoodSafe) input index value =
      Real.ENNReal.finite (meaning likelihood likelihoodSafe (value, index, input)) := by
  unfold weight
  rw [score_apply _ _ likelihoodSafe, scoreValue_apply, SFinite.mass_map, SFinite.mass_score]

noncomputable def chronologicalWeight (effect : Code (element :: .nat :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier) :
    Nat → List (space element).Carrier → Real.ENNReal
  | _, [] => Real.ENNReal.one
  | index, value :: values =>
      Real.ENNReal.mul (weight effect effectSafe input index value)
        (chronologicalWeight effect effectSafe input (index + 1) values)

@[trust_claim] theorem step_apply (effect : Code (element :: .nat :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (index : Nat) (value : (space element).Carrier) :
    meaning (step effect) (step_safe effectSafe) (value, index, input) =
      SFinite.scale (space .nat)
        (weight effect effectSafe input index value, SFinite.pure (space .nat) (index + 1)) := by
  refine (bind_sfin_everywhere effect _ (step_safe effectSafe) effectSafe
      (Safe.lift (Safe.ret (Safe.binary _ (Safe.var _) (Safe.nat _)))) (value, index, input)).trans
    ?_
  have after : Hom.comp
        (meaning (Code.lift (Code.ret (Val.natAdd (.var (.tail (.tail .head))) (.nat 1))))
          (Safe.lift (Safe.ret (Safe.binary _ (Safe.var _) (Safe.nat _)))))
        (Space.pair (Hom.identity _) (Hom.constant _ _ (value, index, input))) =
      Hom.constant (space .unit) (SFinite.object (space .nat))
        (SFinite.pure (space .nat) (index + 1)) := by
    apply Hom.ext
    intro unitValue
    rw [show unitValue = () from rfl]
    exact (lift_ret_apply _ _ (Safe.binary _ (Safe.var _) (Safe.nat _)) _).trans (congrArg
      (SFinite.pure _) (by
        rw [binary_apply _ _ _ _ (Safe.var _) (Safe.nat _), var_apply, nat_apply]
        rfl))
  rw [after, SFinite.bind_const]
  rfl

@[trust_claim] theorem rest_apply (effect : Code (element :: .nat :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier) :
    ∀ (values : List (space element).Carrier) (index : Nat),
      Fold.rest (step effect) (step_safe effectSafe) input values index =
        SFinite.scale (space .nat)
          (chronologicalWeight effect effectSafe input index values,
            SFinite.pure (space .nat) (index + values.length))
  | [], index => by rw [chronologicalWeight, SFinite.scale_one]; rfl
  | value :: values, index => by
      rw [Fold.rest_cons_sfin, step_apply, ← SFinite.scale_bind, SFinite.pure_bind,
        rest_apply effect effectSafe input values (index + 1), SFinite.scale_scale]
      exact congrArg
        (fun final =>
          SFinite.scale (space .nat)
            (chronologicalWeight effect effectSafe input index (value :: values),
              SFinite.pure (space .nat) final))
        (by simp [Nat.add_assoc, Nat.add_comm])

def scores (effect : Code (element :: .nat :: context) .sfin .unit)
    (values : Val context (.list element)) : Code context .sfin .nat :=
  ch% Code.foldM (lift (pure 0)) (step effect) values

@[trust_claim] theorem scores_safe {effect : Code (element :: .nat :: context) .sfin .unit}
    {values : Val context (.list element)} (effectSafe : Safe effect Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (scores effect values) Measure.Set.univ :=
  Fold.foldM_safe (Safe.lift (Safe.ret (Safe.nat _))) (step_safe effectSafe) valuesSafe

@[trust_claim] theorem scores_apply (effect : Code (element :: .nat :: context) .sfin .unit)
    (values : Val context (.list element)) (effectSafe : Safe effect Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (scores effect values) (scores_safe effectSafe valuesSafe) input =
      SFinite.scale (space .nat)
        (chronologicalWeight effect effectSafe input 0
            (FirstOrder.List.decode (meaning values valuesSafe input)),
          SFinite.pure (space .nat)
            (FirstOrder.List.decode (meaning values valuesSafe input)).length) := by
  refine (foldM_sfin_apply _ _ _ (scores_safe effectSafe valuesSafe)
      (Safe.lift (Safe.ret (Safe.nat _))) (step_safe effectSafe) valuesSafe input).trans
    ?_
  rw [lift_ret_apply _ _ (Safe.nat _), nat_apply]
  change SFinite.bind (SFinite.pure (space .nat) (0 : Nat)) _ = _
  rw [SFinite.pure_bind]
  exact (rest_apply effect effectSafe input
      (FirstOrder.List.decode (meaning values valuesSafe input)) 0).trans
    (congrArg
      (fun final =>
        SFinite.scale (space .nat)
          (chronologicalWeight effect effectSafe input 0
              (FirstOrder.List.decode (meaning values valuesSafe input)),
            SFinite.pure (space .nat) final))
      (Nat.zero_add _))

def project (effect : Code (element :: .nat :: context) .sfin .unit)
    (values : Val context (.list element)) (output : Val context result) :
    Code context .sfin result :=
  ch% do
    let count ← scores effect values
    lift (pure output)

@[trust_claim] theorem project_safe {effect : Code (element :: .nat :: context) .sfin .unit}
    {values : Val context (.list element)} {output : Val context result}
    (effectSafe : Safe effect Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) :
    Safe (project effect values output) Measure.Set.univ :=
  Safe.bind (scores_safe effectSafe valuesSafe) (Safe.lift (Safe.ret (Safe.rename _ _ outputSafe)))

@[trust_claim] theorem project_apply (effect : Code (element :: .nat :: context) .sfin .unit)
    (values : Val context (.list element)) (output : Val context result)
    (effectSafe : Safe effect Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (project effect values output) (project_safe effectSafe valuesSafe outputSafe) input =
      SFinite.scale (space result)
        (chronologicalWeight effect effectSafe input 0
            (FirstOrder.List.decode (meaning values valuesSafe input)),
          SFinite.pure (space result) (meaning output outputSafe input)) := by
  refine (bind_sfin_everywhere _ _ (project_safe effectSafe valuesSafe outputSafe)
      (scores_safe effectSafe valuesSafe) (Safe.lift (Safe.ret (Safe.rename _ _ outputSafe)))
      input).trans
    ?_
  rw [scores_apply, ← SFinite.scale_bind, SFinite.pure_bind]
  exact congrArg
    (fun law =>
      SFinite.scale (space result)
        (chronologicalWeight effect effectSafe input 0
            (FirstOrder.List.decode (meaning values valuesSafe input)),
          law))
    ((lift_ret_apply _ _ (Safe.rename _ _ outputSafe) _).trans (congrArg (SFinite.pure _)
      (rename_at output outputSafe (Renaming.weaken .nat) (Safe.rename _ _ outputSafe) _ input
        (fun _ => rfl))))

@[trust_claim] theorem project_read_apply (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) (effect : Code (element :: .nat :: context) .sfin .unit)
    (output : Val context result) (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (project effect (read table keys) output)
        (project_safe effectSafe (read_safe tableSafe keysSafe) outputSafe) input =
      SFinite.scale (space result)
        (chronologicalWeight effect effectSafe input 0
            (Measure.Stick.readAtoms (FirstOrder.List.decode (meaning keys keysSafe input))
              (meaning table tableSafe input)),
          SFinite.pure (space result) (meaning output outputSafe input)) := by
  rw [project_apply effect (read table keys) output effectSafe (read_safe tableSafe keysSafe)
      outputSafe input,
    read_apply, FirstOrder.List.decode_encode]

def memo (base : Code context .prob element) : Code context .prob (.arrow .nat element) :=
  ch% mem Key.nat fun key => base

@[trust_claim] theorem memo_safe (firstOrder : Syntax.FirstOrder element)
    {base : Code context .prob element} (baseSafe : Safe base Measure.Set.univ) :
    Safe (memo base) Measure.Set.univ :=
  Safe.mem_firstOrder .nat (Safe.rename _ _ baseSafe) firstOrder

@[trust_claim] theorem memo_product (firstOrder : Syntax.FirstOrder element)
    (base : Code context .prob element) (baseSafe : Safe base Measure.Set.univ)
    (input : (environment context).Carrier) :
    Measure.Pi.IsProduct
      (lawMeasure .prob (.memo .nat firstOrder)
        (meaning (memo base) (memo_safe firstOrder baseSafe) input))
      (fun _ : Nat => lawMeasure .prob firstOrder (meaning base baseSafe input)) := by
  have product := memValue_isProduct .nat firstOrder
    (meaning (base.rename (Renaming.weaken .nat)) (Safe.rename _ _ baseSafe)) input
  have read := congrArg (fun hom => Hom.toFun hom input)
    (mem_firstOrder .nat (base.rename (Renaming.weaken .nat)) (Safe.rename _ _ baseSafe) firstOrder)
  change meaning (memo base) (memo_safe firstOrder baseSafe) input = _ at read
  rw [read]
  exact product.congr_laws fun key =>
    congrArg (lawMeasure .prob firstOrder)
      (rename_at base baseSafe (Renaming.weaken .nat) (Safe.rename _ _ baseSafe) (key, input) input
        (fun _ => rfl))

def memoProject (base : Code context .prob element) (keys : Val context (.list .nat))
    (effect : Code (element :: .nat :: .arrow .nat element :: context) .sfin .unit)
    (output : Val (.arrow .nat element :: context) result) : Code context .sfin result :=
  ch% do
    let table ← memo base
    project effect (read (ch% captured ⊢ captured) (keys.weaken (.arrow .nat element))) output

@[trust_claim] theorem memoProject_safe (firstOrder : Syntax.FirstOrder element)
    {base : Code context .prob element} {keys : Val context (.list .nat)}
    {effect : Code (element :: .nat :: .arrow .nat element :: context) .sfin .unit}
    {output : Val (.arrow .nat element :: context) result} (baseSafe : Safe base Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) :
    Safe (memoProject base keys effect output) Measure.Set.univ :=
  Safe.bind (memo_safe firstOrder baseSafe)
    (project_safe effectSafe (read_safe (Safe.var _) (Safe.rename _ _ keysSafe)) outputSafe)

@[trust_claim] theorem memoProject_apply (firstOrder : Syntax.FirstOrder element)
    (base : Code context .prob element) (keys : Val context (.list .nat))
    (effect : Code (element :: .nat :: .arrow .nat element :: context) .sfin .unit)
    (output : Val (.arrow .nat element :: context) result) (baseSafe : Safe base Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) (input : (environment context).Carrier)
    (region : Measure.Set (space result).Carrier)
    (measured : (space result).toMeasurable.Measurable region) :
    (meaning (memoProject base keys effect output)
          (memoProject_safe firstOrder baseSafe keysSafe effectSafe outputSafe) input).val
        region =
      Measure.lintegral
        (SFinite.ofProbability (meaning (memo base) (memo_safe firstOrder baseSafe) input)).val
        (fun table =>
          Real.ENNReal.mul
            (chronologicalWeight effect effectSafe (table, input) 0
              (Measure.Stick.readAtoms (FirstOrder.List.decode (meaning keys keysSafe input))
                table))
            (if region (meaning output outputSafe (table, input)) then Real.ENNReal.one
            else Real.ENNReal.zero)) := by
  have bindRead := congrArg (fun law : SFinite.Law (space result) => law.val)
    (bind_embed_everywhere (left := .prob) (right := .sfin) (memo base)
      (project effect (read (.var .head) (keys.weaken (.arrow .nat element))) output)
      (memoProject_safe firstOrder baseSafe keysSafe effectSafe outputSafe)
      (memo_safe firstOrder baseSafe)
      (project_safe effectSafe (read_safe (Safe.var _) (Safe.rename _ _ keysSafe)) outputSafe)
      input)
  change (meaning (memoProject base keys effect output) _ input).val = _ at bindRead
  rw [bindRead, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measured)]
  apply Measure.lintegral_congr
  intro table
  change (meaning (project effect (read (.var .head) (keys.weaken (.arrow .nat element))) output)
    (project_safe effectSafe (read_safe (Safe.var _) (Safe.rename _ _ keysSafe)) outputSafe)
      (table, input)).val region = _
  refine (congrArg (fun law : SFinite.Law (space result) => law.val region)
      (project_read_apply (.var .head) (keys.weaken (.arrow .nat element)) effect output
        (Safe.var _) (Safe.rename _ _ keysSafe) effectSafe outputSafe (table, input))).trans
    ?_
  rw [var_apply, SFinite.scale_val, SFinite.pure_val,
    Measure.Measure.smul_apply_measurable _ _
      (by exact measured), Measure.Measure.dirac_apply _ _ (by exact measured)]
  exact congrArg
    (fun keysValue =>
      Real.ENNReal.mul
        (chronologicalWeight effect effectSafe (table, input) 0
          (Measure.Stick.readAtoms (FirstOrder.List.decode (element := .nat) keysValue) table))
        (if region (meaning output outputSafe (table, input)) then Real.ENNReal.one
        else Real.ENNReal.zero))
    (rename_at keys keysSafe (Renaming.weaken (.arrow .nat element)) (Safe.rename _ _ keysSafe)
      (table, input) input (fun _ => rfl))

@[trust_claim] theorem memoProject_mass_of_constant (firstOrder : Syntax.FirstOrder element)
    (base : Code context .prob element) (keys : Val context (.list .nat))
    (effect : Code (element :: .nat :: .arrow .nat element :: context) .sfin .unit)
    (output : Val (.arrow .nat element :: context) result) (baseSafe : Safe base Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (outputSafe : Safe output Measure.Set.univ) (input : (environment context).Carrier)
    (factor : Real.ENNReal)
    (constant : ∀ table : (space (.arrow .nat element)).Carrier,
      chronologicalWeight effect effectSafe (table, input) 0
          (Measure.Stick.readAtoms (FirstOrder.List.decode (meaning keys keysSafe input)) table) =
        factor) :
    SFinite.mass (space result)
        (meaning (memoProject base keys effect output)
          (memoProject_safe firstOrder baseSafe keysSafe effectSafe outputSafe) input) =
      factor := by
  rw [SFinite.mass_apply,
    memoProject_apply firstOrder base keys effect output baseSafe keysSafe effectSafe outputSafe
      input Measure.Set.univ (space result).toMeasurable.univ]
  calc
    _ = Measure.lintegral
        (SFinite.ofProbability (meaning (memo base) (memo_safe firstOrder baseSafe) input)).val
        (fun _ => factor) := by
      apply Measure.lintegral_congr
      intro table
      rw [constant]
      simp only [Measure.Set.univ, ↓reduceIte, Real.ENNReal.mul_one]
    _ = factor := by
      rw [Measure.lintegral_const, (SFinite.ofProbability_probability _).univ_eq_one,
        Real.ENNReal.mul_one]

end RePPL.Distributions.Stick.Replay
