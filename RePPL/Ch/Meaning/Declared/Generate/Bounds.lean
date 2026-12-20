module

public import RePPL.Ch.Meaning.Declared.Generate.Unfolding
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Bounds

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Safe.Meaning Meaning.Space Meaning.Space.Types SFinite
open Probability.Real (ENNReal)

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty} {context : Syntax.Core.Ctx}

noncomputable def generate
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier) : SFinite.Law (space (.data children fields sort)) :=
  (Semantic.child fields seed sort).operator
    (least (Semantic.operator fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input)))
    (meaning initial initialSafe input)

@[trust_claim] theorem generate_unfold
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier) :
    generate coalgebra coalgebraSafe sort initial initialSafe input =
      SFinite.map (Data.roll fields sort)
        (SFinite.bind
          (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort
            (meaning initial initialSafe input))
          ((Semantic.layer fields seed (fields.at sort)).operator (least (Semantic.operator fields
            seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input))))) := by
  have step := Semantic.child_step fields seed
    (Unfolding.readCoalgebra coalgebra coalgebraSafe input)
    (least (Semantic.operator fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input)))
    sort (meaning initial initialSafe input)
  rw [least_unfold] at step
  exact step

@[trust_claim] theorem generateWithin_mass_le_one (fuel : Nat)
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier)
    (bounded : ∀ sort, MassBound (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort)) :
    ENNReal.le
      (mass _
        (meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
          (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe) input))
      ENNReal.one := by
  rw [Unfolding.generateWithin_reads fuel coalgebra coalgebraSafe sort initial initialSafe input]
  exact SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) _
    (unroll_mass_le_one _ (Semantic.preserves_mass fields seed _ bounded) fuel) sort _

@[trust_claim] theorem generate_mass_le_one
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier)
    (bounded : ∀ sort, MassBound (Unfolding.readCoalgebra coalgebra coalgebraSafe input sort)) :
    ENNReal.le (mass _ (generate coalgebra coalgebraSafe sort initial initialSafe input))
      ENNReal.one :=
  SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) _
    (least_mass_le_one _ (Semantic.preserves_mass fields seed _ bounded)) sort _

@[trust_claim] theorem generateWithin_mono
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) {first second : Nat}
    (ordered : first ≤ second) (sort : Nat) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ) (input : (environment context).Carrier)
    {set : Measure.Set (space (.data children fields sort)).Carrier}
    (measurable : (space (.data children fields sort)).toMeasurable.Measurable set) :
    ENNReal.le
      ((meaning (Surface.Derived.Declared.Generate.generateWithin first coalgebra sort initial)
          (Safe.generateWithin_safe first coalgebra coalgebraSafe sort initial initialSafe)
          input).val
        set)
      ((meaning (Surface.Derived.Declared.Generate.generateWithin second coalgebra sort initial)
          (Safe.generateWithin_safe second coalgebra coalgebraSafe sort initial initialSafe)
          input).val
        set) := by
  rw [Unfolding.generateWithin_reads first coalgebra coalgebraSafe sort initial initialSafe input,
    Unfolding.generateWithin_reads second coalgebra coalgebraSafe sort initial initialSafe input]
  exact (Semantic.child fields seed sort).monotone _ _ (unroll_le _ ordered) _ set @measurable

@[trust_claim] theorem generate_sup
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier)
    {set : Measure.Set (space (.data children fields sort)).Carrier}
    (measurable : (space (.data children fields sort)).toMeasurable.Measurable set) :
    (generate coalgebra coalgebraSafe sort initial initialSafe input).val set =
      ENNReal.iSup (fun fuel =>
        (meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
            (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe)
            input).val
          set) := by
  unfold generate least
  rw [(Semantic.child fields seed sort).continuous _ _ set @measurable]
  apply congrArg ENNReal.iSup
  funext fuel
  rw [Unfolding.generateWithin_reads fuel coalgebra coalgebraSafe sort initial initialSafe input,
    unroll_eq_prefix]

end RePPL.Ch.Meaning.Declared.Generate.Bounds
