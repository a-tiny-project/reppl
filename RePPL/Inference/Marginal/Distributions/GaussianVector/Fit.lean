module

public import RePPL.Inference.Marginal.Distributions.GaussianVector.Grow
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# A network of a fixed number of nodes

`fitRows count rows` is `rows` cut or filled to exactly `count` rows, so a
family that draws from it has `count` nodes at every statistic. The count is a
numeral of the family, chosen by whoever counts the draws.
-/

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Distributions.GaussianVector.Network (RowTy networkDraw)
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Distributions.Functions.List (appendFn takeAlongFn fillAlongFn takeAlongFn_eval appendFn_eval
  fillAlongFn_eval)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode eval_nilValue
  eval_consValue)

section Fit

variable {c : Ctx}

def ruler : Nat → Val c (.list (.real .all))
  | 0 => ch% ([] : List ℝ)
  | count + 1 =>
    let rest : Val c (.list (.real .all)) := ruler count
    ch% (0 : ℝ) :: rest

def spare : Nat → Val c Rows
  | 0 => ch% ([] : List (ℝ × (List ℝ × ℝ>0)))
  | count + 1 =>
    let rest : Val c Rows := spare count
    ch% ((0 : ℝ), (([] : List ℝ), (1 : ℝ>0))) :: rest

def spareRow : Val c RowTy := ch% ((0 : ℝ), (([] : List ℝ), (1 : ℝ>0)))

def fitRows (count : Nat) (rows : Val c Rows) : Val c Rows :=
  let lengths : Val c (.list (.real .all)) := ruler count
  ch% (foldr
      (fun spent rest left =>
        let step :=
          match listView left with
          | inl _ => (((0 : ℝ), (([] : List ℝ), (1 : ℝ>0))), left)
          | inr cell => cell
        step.1 :: rest step.2)
      (fun left => [])
      lengths : List (ℝ × (List ℝ × ℝ>0)) → List (ℝ × (List ℝ × ℝ>0))) rows

theorem ruler_pure : (count : Nat) → Pure (ruler (c := c) count)
  | 0 => rfl
  | count + 1 =>
    (Surface.Derived.List.consValue_pure_iff _ _).mpr ⟨rfl, ruler_pure count⟩

theorem ruler_length (env : Env base c) :
    (count : Nat) → (pure : Pure (ruler (c := c) count)) →
      (denoteDecode base (.real .all) ((ruler count).eval base pure env)).length = count
  | 0, pure =>
    (congrArg (fun values => (denoteDecode base (.real .all) values).length)
      (eval_nilValue base pure env)).trans
      (congrArg List.length (denoteDecode_encode base (.real .all) []))
  | count + 1, pure => by
    refine (congrArg (fun values => (denoteDecode base (.real .all) values).length)
      (eval_consValue base pure env)).trans ?_
    refine (congrArg List.length (denoteDecode_encode base (.real .all) _)).trans ?_
    exact congrArg Nat.succ (ruler_length env count _)

theorem spare_pure : (count : Nat) → Pure (spare (c := c) count)
  | 0 => rfl
  | count + 1 =>
    (Surface.Derived.List.consValue_pure_iff _ _).mpr ⟨rfl, spare_pure count⟩

theorem take_append_replicate {α : Type} (count more : Nat) (enough : count ≤ more)
    (front : List α) (fill : α) :
    (front ++ List.replicate more fill).take count =
      (front ++ List.replicate count fill).take count := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [← List.replicate_append_replicate, ← List.append_assoc, List.take_append_of_le_length]
  simp only [List.length_append, List.length_replicate]
  omega

theorem fitRows_pure (count : Nat) {rows : Val c Rows} (rowsPure : Syntax.Core.Pure rows) :
    Syntax.Core.Pure (fitRows count rows) :=
  Bool.and_eq_true_iff.mpr
    ⟨(Surface.Derived.List.foldValue_pure_iff _ _ _).mpr ⟨rfl, rfl, ruler_pure count⟩, rowsPure⟩

theorem fitRows_decode (env : Env base c) (count : Nat) {rows : Val c Rows}
    (rowsPure : Syntax.Core.Pure rows) (pure : Syntax.Core.Pure (fitRows count rows)) :
    ∃ more : List (RowTy.denote base), more.length = count ∧
      denoteDecode base RowTy ((fitRows count rows).eval base pure env) =
        (denoteDecode base RowTy (rows.eval base rowsPure env) ++ more).take count := by
  have fillPure : Syntax.Core.Pure (spareRow (c := c)) := rfl
  refine ⟨List.replicate count ((spareRow (c := c)).eval base fillPure env),
    List.length_replicate, ?_⟩
  revert pure
  unfold fitRows
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left pure)
  simp only [phrase_eval]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, eval_consValue, eval_nilValue,
    Surface.Derived.ListLaw.eval_viewValue]
  have sized := ruler_length env count (ruler_pure count)
  generalize Phrase.eval base rows rowsPure env = values
  generalize (ruler count).eval base (ruler_pure count) env = lengths at sized
  subst sized
  generalize denoteDecode base (.real .all) lengths = budget
  induction budget generalizing values with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.length_nil, List.take_zero]
  | cons spent budget held =>
      cases listed : denoteDecode base RowTy values with
      | nil =>
          have next := held values
          rw [listed] at next
          simp only [List.foldr_cons, listed, denoteDecode_encode, List.length_cons,
            List.nil_append, List.replicate_succ, List.take_succ_cons, next]
          simp only [spareRow, phrase_eval, eval_nilValue]
      | cons row rest =>
          have next := held (denoteEncode base RowTy rest)
          rw [denoteDecode_encode] at next
          simp only [List.foldr_cons, listed, denoteDecode_encode, List.length_cons,
            List.cons_append, List.take_succ_cons, next,
            take_append_replicate budget.length (budget.length + 1) (Nat.le_succ _)]

end Fit

/-- Aligns a Gaussian belief network `rows` to the active state dimension marked
by `lengths`, keeping the leading rows or padding any missing entries with
independent standard normal nodes (mean `0`, variance `1`).

`rows` cut or filled to the length of `lengths`, the fill a node that
reads no other, at mean zero and variance one. `fitRows` is this at a count's
ruler, and a program that fits its rows calls it by name. -/
ch def fitTo (lengths : List ℝ) (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢ List (ℝ × (List ℝ × ℝ>0)) :=
  (foldr
    (fun spent rest left =>
      let step :=
        match listView left with
        | inl _ => (((0 : ℝ), (([] : List ℝ), (1 : ℝ>0))), left)
        | inr cell => cell
      step.1 :: rest step.2)
    (fun left => [])
    lengths : List (ℝ × (List ℝ × ℝ>0)) → List (ℝ × (List ℝ × ℝ>0))) rows

def fitGiven {context : Ctx} (count : Nat) (rows : Val context Rows) :
    Substitution [Rows, .list (.real .all)] context := fun
  | .head => rows
  | .tail .head => ruler count

def fitted (count : Nat) : Val [Rows] Rows := ch% rows ⊢ fitTo (ruler count) rows

theorem fitted_pure (count : Nat) : Syntax.Core.Pure (fitted count) := fitRows_pure count rfl

theorem fitted_safe (count : Nat) : Safe (fitted count) Measure.Set.univ :=
  Safe.of_pure (fitted_pure count) _

noncomputable def fitAt (count : Nat) (statistic : (space Rows).Carrier) : (space Rows).Carrier :=
  Safe.Meaning.meaning (fitted count) (fitted_safe count) (statistic, ())

theorem fitAt_atomic (count : Nat) (statistic : (space Rows).Carrier) :
    Space.Comparison.toAtomic rowsCarrier (fitAt count statistic) =
      (fitted count).eval base (fitted_pure count)
        (Space.Comparison.toAtomic rowsCarrier statistic, ()) :=
  Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro)
    rowsCarrier (fitted count) (fitted_pure count) (fitted_safe count) (statistic, ())

theorem rowsOf_fitAt (count : Nat) (statistic : (space Rows).Carrier) :
    ∃ more : Law.Rows, more.length = count ∧
      rowsOf (fitAt count statistic) = (rowsOf statistic ++ more).take count := by
  obtain ⟨more, sized, read⟩ := fitRows_decode (c := [Rows]) (rows := .var .head)
    (Space.Comparison.toAtomic rowsCarrier statistic, ()) count rfl (fitted_pure count)
  refine ⟨more, sized, ?_⟩
  unfold rowsOf
  rw [fitAt_atomic]
  simp only [phrase_eval, Var.get] at read
  exact read

attribute [local irreducible] fitTo fitted

theorem length_fitAt (count : Nat) (statistic : (space Rows).Carrier) :
    (rowsOf (fitAt count statistic)).length = count := by
  obtain ⟨more, sized, read⟩ := rowsOf_fitAt count statistic
  rw [read, List.length_take, List.length_append, sized]
  omega

theorem fitAt_fixed (count : Nat) (statistic : (space Rows).Carrier)
    (sized : (rowsOf statistic).length = count) : fitAt count statistic = statistic := by
  have decoded : rowsOf (fitAt count statistic) = rowsOf statistic := by
    obtain ⟨more, _, read⟩ := rowsOf_fitAt count statistic
    rw [read, ← sized, List.take_left' rfl]
  have atomic := congrArg (denoteEncode base RowTy) decoded
  unfold rowsOf at atomic
  rw [RePPL.Ch.Surface.Derived.ListLaw.denoteEncode_decode,
    RePPL.Ch.Surface.Derived.ListLaw.denoteEncode_decode] at atomic
  have back := congrArg (Space.Comparison.ofAtomic rowsCarrier) atomic
  rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back


def onto {context : Ctx} {S : Ty} (value : Val context S) : Substitution [S] context :=
  (Assignment.cons value .nil).substitution

theorem onto_safe {context : Ctx} {S : Ty} {value : Val context S}
    (safe : Safe value Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [S] ty), Safe (onto value boundVar) Measure.Set.univ := fun
  | .head => safe

def fitOf {context : Ctx} (count : Nat) (rows : Val context Rows) : Val context Rows :=
  ch% fitted count rows

theorem fitOf_safe {context : Ctx} (count : Nat) {rows : Val context Rows}
    (rowsSafe : Safe rows Measure.Set.univ) : Safe (fitOf count rows) Measure.Set.univ :=
  Safe.subst _ _ (onto_safe rowsSafe) (fitted_safe count)

theorem meaning_fitOf {context : Ctx} (count : Nat) {rows : Val context Rows}
    (rowsSafe : Safe rows Measure.Set.univ) (safe : Safe (fitOf count rows) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (fitOf count rows) safe input =
      fitAt count (Safe.Meaning.meaning rows rowsSafe input) :=
  Safe.Meaning.subst_at (fitted count) (fitted_safe count) _ (onto_safe rowsSafe) safe input
    (Safe.Meaning.meaning rows rowsSafe input, ()) fun
    | .head => rfl

attribute [local irreducible] fitOf

@[reducible] def fitDraw (count : Nat) : Code [Rows] .prob Nodes := ch% nodesDraw (fitted count)

noncomputable def fitDraws (count : Nat) : DrawFamily Rows Nodes where
  draw := fitDraw count
  drawSafe := networkCell.toDrawFamily.call_safe (onto (fitted count)) (fitted_safe count)

private theorem drawLaw_of_subst {S D : Ty} (fam : DrawFamily S D) (d : Code [S] .prob D)
    (hd : fam.draw = d) (v : Val [S] S) (vSafe : Safe v Measure.Set.univ)
    (subSafe : Safe (d.subst (onto v)) Measure.Set.univ) (s : (space S).Carrier) :
    Space.Monad.Laws.embed .prob (space D)
        (Safe.Meaning.meaning (d.subst (onto v)) subSafe (s, ())) =
      fam.drawLaw (Safe.Meaning.meaning v vSafe (s, ())) := by
  cases fam with
  | mk draw drawSafe =>
    dsimp only at hd
    subst hd
    exact DrawFamily.law_call ⟨draw, drawSafe⟩ (onto v) (onto_safe vSafe) subSafe (s, ())

theorem fitDraws_law (count : Nat) (statistic : (space Rows).Carrier) :
    (fitDraws count).drawLaw statistic = networkCell.toDrawFamily.drawLaw (fitAt count statistic) :=
  drawLaw_of_subst networkCell.toDrawFamily nodesDraw rfl (fitted count) (fitted_safe count)
    (fitDraws count).drawSafe statistic

attribute [local irreducible] fitAt

def frontGiven (count : Nat) : Val [.product Rows Nodes] (.product Rows Nodes) :=
  ch% state ⊢ (fitOf count state.1, state.2)

theorem frontGiven_safe (count : Nat) : Safe (frontGiven count) Measure.Set.univ :=
  Safe.pair (fitOf_safe count (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))

private theorem two_safe {context : Ctx} {A B : Ty}
    {first : Val context A} {second : Val context B}
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [A, B] ty), Safe (two first second boundVar) Measure.Set.univ
  | _, .head => firstSafe
  | _, .tail .head => secondSafe

private theorem two_agrees {context : Ctx} {A B : Ty}
    {first : Val context A} {second : Val context B}
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    {input : (environment context).Carrier} {a : (space A).Carrier} {b : (space B).Carrier}
    (hFirst : Safe.Meaning.meaning first firstSafe input = a)
    (hSecond : Safe.Meaning.meaning second secondSafe input = b) :
    ∀ {ty : Ty} (boundVar : Var [A, B] ty),
      Safe.Meaning.meaning (two first second boundVar) (two_safe firstSafe secondSafe boundVar)
          input =
        lookup boundVar (a, b, ())
  | _, .head => hFirst
  | _, .tail .head => hSecond

def growGiven : Substitution [Nodes, Rows] [Nodes, Rows] :=
  two (.var .head) (fitOf 1 (.var (.tail .head)))

theorem growGiven_safe :
    ∀ {ty : Ty} (boundVar : Var [Nodes, Rows] ty), Safe (growGiven boundVar) Measure.Set.univ :=
  two_safe (Safe.var _) (fitOf_safe 1 (Safe.var _))

def rowsGiven (count : Nat) : Substitution [Rows, Rows] [Rows, Rows] :=
  two (fitOf count (.var .head)) (fitOf 1 (.var (.tail .head)))

theorem rowsGiven_safe (count : Nat) :
    ∀ {ty : Ty} (boundVar : Var [Rows, Rows] ty),
      Safe (rowsGiven count boundVar) Measure.Set.univ :=
  two_safe (fitOf_safe count (Safe.var _)) (fitOf_safe 1 (Safe.var _))

noncomputable def growFit (count : Nat) : Chain (fitDraws count) Rows Nodes where
  rootStat := Rows
  condStat := Rows
  root := fitDraws (count + 1)
  cond := ⟨frontDraw.subst (onto (frontGiven count)),
    Safe.subst _ _ (onto_safe (frontGiven_safe count)) frontDraw_safe⟩
  kernel := growDraw.subst growGiven
  extend := growRows.subst (rowsGiven count)
  kernelSafe := Safe.subst _ _ growGiven_safe growDraw_safe
  extendSafe := Safe.subst _ _ (rowsGiven_safe count) growRows_safe

theorem meaning_fitOf_var {context : Ctx} (count : Nat) (boundVar : Var context Rows)
    (safe : Safe (fitOf count (.var boundVar)) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (fitOf count (.var boundVar)) safe input =
      fitAt count (lookup boundVar input) :=
  (meaning_fitOf count (Safe.var _) safe input).trans
    (congrArg (fitAt count) (Safe.Values.var_apply boundVar _ input))

theorem growFit_extendAt (count : Nat) (statistic parameter : (space Rows).Carrier) :
    (growFit count).extendAt statistic parameter =
      growChain.extendAt (fitAt count statistic) (fitAt 1 parameter) :=
  Safe.Meaning.subst_at growRows growRows_safe _ (rowsGiven_safe count) _ (statistic, parameter, ())
    (fitAt count statistic, fitAt 1 parameter, ())
    (two_agrees (fitOf_safe count (Safe.var _)) (fitOf_safe 1 (Safe.var _))
      (meaning_fitOf_var count .head _ _) (meaning_fitOf_var 1 (.tail .head) _ _))

theorem growFit_kernelAt (count : Nat) (parameter : (space Rows).Carrier) :
    (growFit count).kernelAt parameter = growChain.kernelAt (fitAt 1 parameter) := by
  ext value
  rw [Chain.kernelAt_apply, Chain.kernelAt_apply]
  exact congrArg (Space.Monad.Laws.embed .prob _)
    (Safe.Meaning.subst_at growDraw growDraw_safe _ growGiven_safe _ (value, parameter, ())
      (value, fitAt 1 parameter, ())
      (two_agrees (Safe.var _) (fitOf_safe 1 (Safe.var _))
        (Safe.Values.var_apply _ _ _) (meaning_fitOf_var 1 (.tail .head) _ _)))

theorem meaning_frontGiven (count : Nat) (statistic : (space Rows).Carrier)
    (child : (space Nodes).Carrier) :
    Safe.Meaning.meaning (frontGiven count) (frontGiven_safe count) ((statistic, child), ()) =
      (fitAt count statistic, child) := by
  have given : Safe.Meaning.meaning (Phrase.var (.head : Var [.product Rows Nodes] _)) (Safe.var _)
      ((statistic, child), ()) = (statistic, child) :=
    Safe.Values.var_apply _ _ _
  have first : Safe.Meaning.meaning
      (Phrase.projectFirst (Phrase.var (.head : Var [.product Rows Nodes] _)))
      (Safe.projectFirst (Safe.var _)) ((statistic, child), ()) = statistic :=
    (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans (congrArg Prod.fst given)
  have second : Safe.Meaning.meaning
      (Phrase.projectSecond (Phrase.var (.head : Var [.product Rows Nodes] _)))
      (Safe.projectSecond (Safe.var _)) ((statistic, child), ()) = child :=
    (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans (congrArg Prod.snd given)
  refine (Safe.Rules.pair_apply _ _ _ (fitOf_safe count (Safe.projectFirst (Safe.var _)))
    (Safe.projectSecond (Safe.var _)) _).trans (Prod.ext ?_ second)
  exact (meaning_fitOf count (Safe.projectFirst (Safe.var _)) _ _).trans
    (congrArg (fitAt count) first)

theorem growFit_condAt (count : Nat) (statistic : (space Rows).Carrier) :
    (growFit count).condAt statistic = growChain.condAt (fitAt count statistic) := by
  ext child
  exact congrArg (Space.Monad.Laws.embed .prob _)
    (Safe.Meaning.subst_at frontDraw frontDraw_safe _ (onto_safe (frontGiven_safe count)) _
      ((statistic, child), ()) ((fitAt count statistic, child), ()) fun
      | .head => meaning_frontGiven count statistic child)

theorem flips_congr {P C : Space _} {prior prior' : SFinite.Law P}
    {kernel kernel' : Hom P (SFinite.object C)} {root root' : SFinite.Law C}
    {cond cond' : Hom C (SFinite.object P)} (priors : prior = prior') (kernels : kernel = kernel')
    (roots : root = root') (conds : cond = cond') (flips : Square.Flips prior' kernel' root' cond') :
    Square.Flips prior kernel root cond := by
  subst priors kernels roots conds
  exact flips

theorem growFit_flips (count : Nat) : (growFit count).Flips := fun statistic parameter => by
  have grown := growChain_flips (fitAt count statistic) (fitAt 1 parameter)
  have extended := growFit_extendAt count statistic parameter
  have rootSized : (rowsOf (growChain.extendAt (fitAt count statistic) (fitAt 1 parameter)).1).length =
      count + 1 := by
    rw [root_rows, List.length_append, length_fitAt, length_fitAt]
  have condSized : (rowsOf (growChain.extendAt (fitAt count statistic) (fitAt 1 parameter)).2).length =
      count := by
    rw [cond_rows, length_fitAt]
  exact flips_congr (fitDraws_law count statistic) (growFit_kernelAt count parameter)
    ((fitDraws_law (count + 1) _).trans (congrArg networkCell.toDrawFamily.drawLaw
      ((congrArg (fitAt (count + 1)) (congrArg Prod.fst extended)).trans
        (fitAt_fixed _ _ rootSized))))
    ((growFit_condAt count _).trans (congrArg growChain.condAt
      ((congrArg (fitAt count) (congrArg Prod.snd extended)).trans (fitAt_fixed _ _ condSized))))
    grown

def seenGiven (count : Nat) : Substitution [Rows, ObservationTy] [Rows, ObservationTy] :=
  two (fitOf count (.var .head)) (.var (.tail .head))

theorem seenGiven_safe (count : Nat) :
    ∀ {ty : Ty} (boundVar : Var [Rows, ObservationTy] ty),
      Safe (seenGiven count boundVar) Measure.Set.univ :=
  two_safe (fitOf_safe count (Safe.var _)) (Safe.var _)

noncomputable def fitCell (count : Nat) : CellFamily Rows Nodes ObservationTy where
  toDrawFamily := fitDraws count
  likelihood := networkCell.likelihood
  weight := networkCell.weight.subst (seenGiven count)
  move := networkCell.move.subst (seenGiven count)
  likelihoodSafe := networkCell.likelihoodSafe
  weightSafe := Safe.subst _ _ (seenGiven_safe count) networkCell.weightSafe
  moveSafe := Safe.subst _ _ (seenGiven_safe count) networkCell.moveSafe

theorem seenGiven_agrees (count : Nat) (statistic : (space Rows).Carrier)
    (observation : (space ObservationTy).Carrier) {ty : Ty} :
    (boundVar : Var [Rows, ObservationTy] ty) →
      Safe.Meaning.meaning (seenGiven count boundVar) (seenGiven_safe count boundVar)
          (statistic, observation, ()) =
        lookup boundVar (fitAt count statistic, observation, ()) :=
  two_agrees (fitOf_safe count (Safe.var _)) (Safe.var _)
    (meaning_fitOf_var count .head _ _) (Safe.Values.var_apply _ _ _)

theorem fitCell_weightAt (count : Nat) (observation : (space ObservationTy).Carrier)
    (statistic : (space Rows).Carrier) :
    (fitCell count).weightAt observation statistic =
      networkCell.weightAt observation (fitAt count statistic) :=
  congrArg Real.ENNReal.finite
    (Safe.Meaning.subst_at networkCell.weight networkCell.weightSafe _ (seenGiven_safe count) _
      (statistic, observation, ()) (fitAt count statistic, observation, ())
      (seenGiven_agrees count statistic observation))

theorem fitCell_moveAt (count : Nat) (observation : (space ObservationTy).Carrier)
    (statistic : (space Rows).Carrier) :
    (fitCell count).moveAt observation statistic =
      networkCell.moveAt observation (fitAt count statistic) :=
  Safe.Meaning.subst_at networkCell.move networkCell.moveSafe _ (seenGiven_safe count) _
    (statistic, observation, ()) (fitAt count statistic, observation, ())
    (seenGiven_agrees count statistic observation)

private theorem absorbs_congr {α β γ : Type} {w w' : α → β} (s : γ → α → β)
    {draw draw' post post' : α} {weight weight' : γ}
    (hW : w = w') (hDraw : draw = draw') (hPost : post = post') (hWeight : weight = weight')
    (absorbed : w' draw' = s weight' post') : w draw = s weight post := by
  subst hW hDraw hPost hWeight
  exact absorbed

private theorem likelihoodAt_eq {S D O : Ty} (a b : CellFamily S D O)
    (h : a.likelihood = b.likelihood) (obs : (space O).Carrier) :
    a.likelihoodAt obs = b.likelihoodAt obs := by
  cases a; cases b
  dsimp only at h
  subst h
  rfl

private theorem fitCell_likelihoodAt (count : Nat) (observation : (space ObservationTy).Carrier) :
    (fitCell count).likelihoodAt observation = networkCell.likelihoodAt observation :=
  likelihoodAt_eq (fitCell count) networkCell rfl observation

theorem fitCell_absorbs (count : Nat) : (fitCell count).Absorbs := fun statistic observation => by
  have absorbed := networkCell_absorbs (fitAt count statistic) observation
  have sized : (rowsOf (networkCell.moveAt observation (fitAt count statistic))).length = count := by
    rw [moveAt_reading, Law.length_collapse, length_fitAt]
  have laws : (fitCell count).drawLaw ((fitCell count).moveAt observation statistic) =
      networkCell.drawLaw (networkCell.moveAt observation (fitAt count statistic)) :=
    (fitDraws_law count _).trans (congrArg networkCell.toDrawFamily.drawLaw
      ((congrArg (fitAt count) (fitCell_moveAt count observation statistic)).trans
        (fitAt_fixed _ _ sized)))
  exact absorbs_congr (fun w p => SFinite.scale (space Nodes) (w, p))
    (congrArg (fun l => (SFinite.weight l).apply) (fitCell_likelihoodAt count observation))
    (fitDraws_law count statistic) laws
    (fitCell_weightAt count observation statistic) absorbed

def fitRowsUpdate (count : Nat) : Val [Rows, ObservationTy] (.product (.real .nonneg) Rows) :=
  rowsUpdate.subst (seenGiven count)

theorem fitRowsUpdate_safe (count : Nat) : Safe (fitRowsUpdate count) Measure.Set.univ :=
  Safe.subst _ _ (seenGiven_safe count) rowsUpdate_safe

theorem fitRowsUpdate_fst_eq (count : Nat) (statistic : (space Rows).Carrier)
    (observation : (space ObservationTy).Carrier) :
    (Safe.Meaning.meaning (fitRowsUpdate count) (fitRowsUpdate_safe count) (statistic, observation, ())).1 =
      Safe.Meaning.meaning (fitCell count).weight (fitCell count).weightSafe (statistic, observation, ()) := by
  have hU := Safe.Meaning.subst_at rowsUpdate rowsUpdate_safe (seenGiven count) (seenGiven_safe count)
    (fitRowsUpdate_safe count) (statistic, observation, ()) (fitAt count statistic, observation, ())
    (seenGiven_agrees count statistic observation)
  have hW := Safe.Meaning.subst_at networkCell.weight networkCell.weightSafe (seenGiven count)
    (seenGiven_safe count) (fitCell count).weightSafe (statistic, observation, ())
    (fitAt count statistic, observation, ()) (seenGiven_agrees count statistic observation)
  exact (congrArg Prod.fst hU).trans ((rowsUpdate_fst_eq _ _).trans hW.symm)

theorem fitRowsUpdate_snd_eq (count : Nat) (statistic : (space Rows).Carrier)
    (observation : (space ObservationTy).Carrier) :
    (Safe.Meaning.meaning (fitRowsUpdate count) (fitRowsUpdate_safe count) (statistic, observation, ())).2 =
      Safe.Meaning.meaning (fitCell count).move (fitCell count).moveSafe (statistic, observation, ()) := by
  have hU := Safe.Meaning.subst_at rowsUpdate rowsUpdate_safe (seenGiven count) (seenGiven_safe count)
    (fitRowsUpdate_safe count) (statistic, observation, ()) (fitAt count statistic, observation, ())
    (seenGiven_agrees count statistic observation)
  have hM := Safe.Meaning.subst_at networkCell.move networkCell.moveSafe (seenGiven count)
    (seenGiven_safe count) (fitCell count).moveSafe (statistic, observation, ())
    (fitAt count statistic, observation, ()) (seenGiven_agrees count statistic observation)
  exact (congrArg Prod.snd hU).trans ((rowsUpdate_snd_eq _ _).trans hM.symm)

end RePPL.Inference.Marginal.Distributions.GaussianVector

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
