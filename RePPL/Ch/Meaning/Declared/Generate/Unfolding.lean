module

public import RePPL.Ch.Meaning.Declared.Generate.Meaning
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Unfolding

open Probability Probability.QuasiBorel Meaning.Safe Meaning.Safe.Meaning Meaning.Space Meaning.Safe.Promote Meaning.Safe.Equations Meaning.Space.Types Meaning.Safe.Values SFinite

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty}

noncomputable def readCoalgebra {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (safe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) : Semantic.Coalgebra fields seed :=
  fun sort =>
    Hom.comp (meaning (coalgebra sort) (safe sort))
      (Space.pair (Hom.identity _) (Hom.constant _ _ input))

@[trust_claim] theorem readCoalgebra_rename {source target : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed source)
    (safe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (mapping : Syntax.Binding.Renaming source target) (original : (environment source).Carrier)
    (input : (environment target).Carrier) (agrees : Meaning.Matches mapping original input) :
    readCoalgebra (coalgebra.rename mapping)
        (fun sort => Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (safe sort)) input =
      readCoalgebra coalgebra safe original := by
  funext sort
  apply Hom.ext
  intro initial
  exact rename_at (coalgebra sort) (safe sort) (Syntax.Binding.Renaming.lift mapping) _
    (initial, input) (initial, original) (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact agrees boundVar)

@[trust_claim] theorem generateWithin_reads :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context) →
      (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) →
      (sort : Nat) →
      (initial : Syntax.Core.Val context seed) →
      (initialSafe : Safe initial Measure.Set.univ) →
      (input : (environment context).Carrier) →
      meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
          (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe) input =
        (Semantic.child fields seed sort).operator
          (SFinite.unroll
            (Semantic.operator fields seed (readCoalgebra coalgebra coalgebraSafe input)) fuel)
          (meaning initial initialSafe input)
  | 0, _, _, _, sort, initial, initialSafe, input =>
      (fail_apply Safe.failOn input).trans (Semantic.child_zero fields seed sort _).symm
  | fuel + 1, context, coalgebra, coalgebraSafe, sort, initial, initialSafe, input => by
      let semantic := readCoalgebra coalgebra coalgebraSafe input
      let family := SFinite.unroll (Semantic.operator fields seed semantic) fuel
      let grow : Surface.Derived.Declared.Generate.Growth children fields seed
          context := fun mapping child value =>
            Surface.Derived.Declared.Generate.generateWithin fuel (coalgebra.rename mapping) child
              value
      have growSafe : Safe.GrowthSafe grow := fun mapping child value valueSafe =>
        Safe.generateWithin_safe fuel (coalgebra.rename mapping)
          (fun sort => Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
          child value valueSafe
      have reads : Meaning.GrowthReads grow growSafe family input := by
        intro target mapping child value valueSafe point agrees
        have read := generateWithin_reads fuel (coalgebra.rename mapping)
          (fun sort => Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
          child value valueSafe point
        rw [readCoalgebra_rename coalgebra coalgebraSafe mapping input point agrees] at read
        exact read
      have layerSafe := Safe.growLayer_safe grow growSafe (fields.at sort)
        (Syntax.Binding.Renaming.weaken (fields.layerOver (fun _ => seed) sort)) (.var .head)
        (Safe.var _)
      have returnedSafe := Safe.roll (region := Measure.Set.univ)
        (Safe.var (.head : Syntax.Core.Var
          (fields.layerOver (.data children fields) sort ::
            fields.layerOver (fun _ => seed) sort ::
            context)
          _))
      have bodySafe := Safe.bind layerSafe (Safe.lift (Safe.ret returnedSafe))
      refine (congrArg (fun reading : Hom _ _ => reading input)
          (meaning_congr
            (Safe.generateWithin_safe (fuel + 1) coalgebra coalgebraSafe sort initial initialSafe)
            (Safe.bind
              (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
              bodySafe)
            (Surface.Derived.Declared.Generate.generateWithin.eq_2
              context coalgebra sort initial fuel))).trans ?_
      refine (bind_embed_everywhere _ _
          (Safe.bind
            (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
            bodySafe)
          (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
          bodySafe input).trans
        ?_
      have step :=
        Semantic.child_step fields seed semantic family sort (meaning initial initialSafe input)
      refine Eq.trans ?_ step.symm
      rw [SFinite.map_bind]
      apply SFinite.bind_congr
      · exact subst_at (coalgebra sort) (coalgebraSafe sort)
          (Syntax.Binding.Substitution.single initial) (single_images initial initialSafe) _ input
          (meaning initial initialSafe input, input) (single_at initial initialSafe input)
      · intro layerValue
        have mapped :=
          Meaning.bind_map_reads _ (.roll (.var .head)) layerSafe returnedSafe
            (Data.roll fields sort) (layerValue, input) (fun generated => by
              rw [meaning_apply]
              exact (rollOn_apply _ _ (Safe.var _) _).trans
                (congrArg (Data.roll fields sort) (varOn_apply _ _ _)))
        have read := Meaning.growLayer_reads grow growSafe family input reads (fields.at sort)
          (Syntax.Binding.Renaming.weaken _) (.var .head) (Safe.var _) (layerValue, input)
          (fun _ => rfl)
        rw [var_apply] at read
        exact mapped.trans (congrArg (SFinite.map (Data.roll fields sort)) read)

end RePPL.Ch.Meaning.Declared.Generate.Unfolding
