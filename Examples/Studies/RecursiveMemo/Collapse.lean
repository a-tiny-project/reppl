module

public import Examples.Studies.RecursiveMemo.Paper
public import Probability.Measure.Exchangeable.CopyUrn.Floor
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface.Notation

@[expose] public noncomputable section

/-! Collapse of the recursively memoized urn. Its body reads one uniform seed, floors the seed scaled by
`i + α` and copies the entry there when the floor falls below `i`, or calls the Gaussian sampler
otherwise. At each lower table that body is the copy urn's body over the program `base`, the
Gaussian at `(0, 1)` (`body_seeded`, `Exchangeable.CopyUrn.seed_copies`). So the urn's table has
the copy urn's laws: its entries at any distinct indices have one joint law (`urn_reindex`), and
given `n` of them an entry at a further index copies each with mass `1 / (n + α)` or draws from
`base` with mass `α / (n + α)` (`urn_predictive`).

The body is split by its source syntax, and each part's reading is built from the core rules,
with the Gaussian call read by `gaussian_call_kernel`, so the sampler's code is never unfolded. -/

set_option autoImplicit false
open RePPL Ch Ch.Syntax.Core Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Carrier.Space

namespace Examples.Studies.RecursiveMemo.Paper.Collapse

abbrev UrnCtx : Ctx := [.nat, .arrow .nat (.sum .unit (.real .all)), .real .positive]
abbrev SplitCtx : Ctx := .nat :: .real .unitInterval :: UrnCtx
abbrev FreshCtx : Ctx := .unit :: SplitCtx

abbrev urnBody : Code UrnCtx .prob (.real .all) :=
  match urn with
  | .memRec _ _ _ body => body
  | _ => ch% promote fail

def bindRest {Γ : Ctx} {g : Syntax.Type.Grade} {τ : Syntax.Type.Ty} (first : Syntax.Type.Ty)
    (grade : Syntax.Type.Grade) (fallback : Code (first :: Γ) grade τ) :
    Code Γ g τ → Code (first :: Γ) grade τ
  | @Phrase.bind _ f _ _ r _ rest =>
      if h : f = first ∧ r = grade then by obtain ⟨rfl, rfl⟩ := h; exact rest else fallback
  | _ => fallback

abbrev urnRest : Code (.real .unitInterval :: UrnCtx) .prob (.real .all) :=
  bindRest (.real .unitInterval) .prob (ch% promote fail) urnBody

abbrev urnSplit : Code SplitCtx .prob (.real .all) :=
  bindRest .nat .prob (ch% promote fail) urnRest

abbrev urnCopy : Code FreshCtx .prob (.real .all) :=
  match urnSplit with
  | .sumCases (left := .unit) (right := .unit) _ first _ => first
  | _ => ch% promote fail

abbrev urnFresh : Code FreshCtx .prob (.real .all) :=
  match urnSplit with
  | .sumCases (left := .unit) (right := .unit) _ _ second => second
  | _ => ch% promote fail

abbrev freshArgument : Val FreshCtx Distributions.Normal.Polar.Proposal.parameterType :=
  ch% (0, 1)

abbrev freshSubstitution : Substitution [Distributions.Normal.Polar.Proposal.parameterType] FreshCtx :=
  (Assignment.cons freshArgument Assignment.nil).substitution

theorem fresh_call : urnFresh = RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst freshSubstitution := rfl

open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

ch def base ⊢ Prob ℝ := gaussian (0, 1)

abbrev BodyContext : FirstOrderContext UrnCtx :=
  .cons .nat (.cons (.memo .nat (.sum .unit (.real .all))) (.cons (.real .positive) .nil))
abbrev SplitContext : FirstOrderContext SplitCtx := .cons .nat (.cons (.real .unitInterval) BodyContext)
abbrev FreshContext : FirstOrderContext FreshCtx := .cons .unit SplitContext

theorem gaussianCall_safe {context : Ctx} (argument : Val context Distributions.Normal.Polar.Proposal.parameterType)
    (pure : Pure argument) :
    Meaning.Safe (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst
      (Assignment.cons argument Assignment.nil).substitution)
      Probability.Measure.Set.univ := by
  apply Meaning.Safe.subst
  · intro ty boundVar
    cases boundVar with
    | head => exact Meaning.Safe.of_pure pure _
    | tail impossible => nomatch impossible
  · exact RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe

theorem freshMeaning : FirstOrderInterpretation FreshContext (.real .all) urnFresh :=
  ⟨gaussianCall_safe freshArgument rfl⟩

theorem baseMeaning : FirstOrderInterpretation FirstOrderContext.nil (.real .all) base :=
  ⟨gaussianCall_safe _ rfl⟩

theorem copyMeaning : FirstOrderInterpretation FreshContext (.real .all) urnCopy :=
  FirstOrderInterpretation.ret rfl

theorem splitMeaning : FirstOrderInterpretation SplitContext (.real .all) urnSplit :=
  FirstOrderInterpretation.sumCases .unit .unit rfl copyMeaning freshMeaning

theorem restMeaning : FirstOrderInterpretation (.cons (.real .unitInterval) BodyContext) (.real .all) urnRest :=
  FirstOrderInterpretation.bind (a := .nat) (FirstOrderInterpretation.ret rfl) splitMeaning

theorem bodyMeaning : FirstOrderInterpretation BodyContext (.real .all) urnBody :=
  FirstOrderInterpretation.bind (a := .real .unitInterval) FirstOrderInterpretation.uniform restMeaning

abbrev urnRank : Val [.nat] .nat := ch% index ⊢ index

theorem urn_core : urn = Code.memRec .nat .nat urnRank urnBody := rfl

theorem urnMeaning : FirstOrderInterpretation (FirstOrderContext.cons (.real .positive) .nil)
    (.memo .nat (.real .all)) urn :=
  ⟨Meaning.Safe.memRecOn .nat .nat rfl (.real .all)
    (Meaning.Safe.safe_restrict urnBody (fun _ _ => trivial) bodyMeaning.safe)⟩


open Probability Probability.Measure Probability.Real

noncomputable def urnBodyKernel (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base) :=
  FirstOrderInterpretation.recursiveBody (.cons (.real .positive) .nil) .nat (.real .all) .nat
    urnRank urnBody urnMeaning (α, ())

theorem body_kernel (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base) (key : Nat) lower set
    (measurable : (Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))).Measurable set) :
    urnBodyKernel α (key, lower, ()) set =
      lintegral Real.uniform01 (fun seed => restMeaning.kernel (seed, key, lower, α, ()) set) := by
  unfold urnBodyKernel
  erw [FirstOrderInterpretation.recursiveBody_apply _ _ _ _ _ _ _ bodyMeaning]
  erw [FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) bodyMeaning restMeaning]
  erw [FirstOrderInterpretation.kernel_uniform_apply]
  rw [Measure.bind_apply _ _ measurable]
  rfl

abbrev baseArgument : Val [] Distributions.Normal.Polar.Proposal.parameterType :=
  ch% (0, 1)

theorem base_call : base = RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst
    (Assignment.cons baseArgument Assignment.nil).substitution := rfl

theorem fresh_kernel (input : Env Carrier.Base.base FreshCtx) :
    freshMeaning.kernel input = baseMeaning.kernel () := by
  let fresh : FirstOrderInterpretation FreshContext (.real .all)
      (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst freshSubstitution) := ⟨freshMeaning.safe⟩
  let closed : FirstOrderInterpretation FirstOrderContext.nil (.real .all)
      (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst
        (Assignment.cons baseArgument Assignment.nil).substitution) :=
    ⟨baseMeaning.safe⟩
  rw [FirstOrderInterpretation.kernel_congr freshMeaning fresh rfl,
    FirstOrderInterpretation.kernel_congr baseMeaning closed rfl,
    RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_call_kernel rfl (Meaning.Safe.of_pure rfl _) fresh input,
    RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_call_kernel rfl (Meaning.Safe.of_pure rfl _) closed ()]
  simp only [freshArgument, baseArgument, phrase_eval]

theorem base_isProbability : (baseMeaning.kernel ()).IsProbability :=
  baseMeaning.kernel_isProbability ()

noncomputable def baseFinite : Measure.SFinite (baseMeaning.kernel ()) :=
  Measure.SFinite.ofFinite base_isProbability.to_finite

open scoped Probability.Real.Grind

noncomputable def floorAt (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base) (key : Nat)
    (seed : Real.UnitInterval) : Nat :=
  Carrier.Base.natFloor (seed.val * (((key : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) +
    (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val)))

open Classical in
theorem rest_kernel (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base) (key : Nat)
    (table : Nat → (Syntax.Type.Ty.real .all).denote Carrier.Base.base) (seed : Real.UnitInterval) set
    (measurable : (Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))).Measurable set) :
    restMeaning.kernel (seed, key, Kernel.lowerTable Kernel.WellOrder.nat id key table, α, ()) set =
      if floorAt α key seed < key then
        (if set (table (floorAt α key seed)) then ENNReal.one else ENNReal.zero)
      else baseMeaning.kernel () set := by
  erw [FirstOrderInterpretation.kernel_ret_bind .nat rfl restMeaning splitMeaning]
  erw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit splitMeaning copyMeaning freshMeaning rfl]
  simp only [phrase_eval, Var.get]
  change (Sum.elim
    (fun value => copyMeaning.kernel (value, floorAt α key seed, seed, key,
      Kernel.lowerTable Kernel.WellOrder.nat id key table, α, ()))
    (fun value => freshMeaning.kernel (value, floorAt α key seed, seed, key,
      Kernel.lowerTable Kernel.WellOrder.nat id key table, α, ()))
    _) set = _
  split
  next truth =>
    have below : floorAt α key seed < key := Nat.blt_eq.mp truth
    rw [ite_eq_left below]
    show copyMeaning.kernel ((), floorAt α key seed, seed, key,
      Kernel.lowerTable Kernel.WellOrder.nat id key table, α, ()) set = _
    erw [FirstOrderInterpretation.kernel_ret_eval (by decide) copyMeaning]
    rw [Measure.dirac_apply _ _ measurable]
    simp [checkedRead, phrase_eval, Var.get, Kernel.lowerTable, Kernel.WellOrder.nat, below]
  next falsity =>
    have below : ¬floorAt α key seed < key := fun lt => by
      have truth : Nat.blt (floorAt α key seed) key = true := Nat.blt_eq.mpr lt
      have other : Nat.blt (floorAt α key seed) key = false := falsity
      rw [truth] at other
      cases other
    rw [ite_eq_right below]
    exact congrArg (fun law : Measure _ => law set) (fresh_kernel _)

theorem natFloor_isFloor : Probability.Analysis.Count.Geometric.IsFloor Carrier.Base.natFloor :=
  fun value count => Carrier.Base.natFloor_eq_iff value count

abbrev Concentration := (Syntax.Type.Ty.real .positive).denote Carrier.Base.base

theorem concentration_positive (α : Concentration) :
    (0 : Probability.Real.Construction.Dedekind.selection.Carrier) <
      (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) := by
  have held : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero α.val :=
    α.property
  rw [← Probability.Real.Grind.zero_eq]
  exact held

open Classical in
theorem body_seeded (α : Concentration) (key : Nat)
    (table : Nat → (Syntax.Type.Ty.real .all).denote Carrier.Base.base) set
    (measurable : (Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))).Measurable set) :
    urnBodyKernel α (key, Kernel.lowerTable Kernel.WellOrder.nat id key table, ()) set =
      lintegral Real.uniform01 (fun seed => if floorAt α key seed < key then
        (if set (table (floorAt α key seed)) then ENNReal.one else ENNReal.zero)
      else baseMeaning.kernel () set) :=
  (body_kernel α key _ set measurable).trans
    (lintegral_congr _ fun seed => rest_kernel α key table seed set measurable)

theorem urn_layered (α : Concentration) :
    Kernel.IsLayered Kernel.WellOrder.nat id (urnBodyKernel α) () (urnMeaning.kernel (α, ())) := by
  have law := FirstOrderInterpretation.kernel_memRec_isLayered (.cons (.real .positive) .nil)
    .nat (.real .all) .nat urnRank urnBody urnMeaning (α, ())
  have sameRank : (fun point : Nat => urnRank.evalV Carrier.Base.base (point, ())) = id := by
    funext point
    simp [urnRank, phrase_eval, Var.get]
  erw [sameRank] at law
  exact law

/-- The urn's entries at any distinct indices have one joint law. -/
theorem urn_reindex (α : Concentration) {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    (urnMeaning.kernel (α, ())).map (fun values position => values (keys position))
        (Space.pi_reindex (fun _ : Nat => Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))) keys) =
      (urnMeaning.kernel (α, ())).map (fun values position => values (other position))
        (Space.pi_reindex (fun _ : Nat => Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))) other) :=
  Exchangeable.CopyUrn.table_reads_reindex (concentration_positive α) (urn_layered α)
    (urnMeaning.kernel_isProbability _) baseFinite base_isProbability
    (Syntax.FirstOrder.standardBorel (.real .all))
    (fun key table => Exchangeable.CopyUrn.seed_copies (source := Space.discrete Unit)
      natFloor_isFloor (concentration_positive α) baseFinite
      base_isProbability key table () (body_seeded α key table))
    keys other injective otherInjective

/-- Given the urn's entries at `n` distinct indices, its entry at a further index copies each of
them with mass `1 / (n + α)` or draws from the Gaussian base with mass `α / (n + α)`. -/
theorem urn_predictive (α : Concentration) {n : Nat} (keys : Fin n → Nat)
    (injective : Function.Injective keys) (x : Nat) (fresh : ∀ k, keys k ≠ x)
    {test : (Fin n → (Syntax.Type.Ty.real .all).denote Carrier.Base.base) → ENNReal}
    (testMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin n =>
      Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))) test)
    {function : (Syntax.Type.Ty.real .all).denote Carrier.Base.base → ENNReal}
    (measurable : ENNRealMeasurable
      (Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))) function) :
    lintegral (urnMeaning.kernel (α, ())) (fun values =>
        ENNReal.mul (test fun k => values (keys k)) (function (values x))) =
      lintegral (urnMeaning.kernel (α, ())) (fun values => ENNReal.mul (test fun k => values (keys k))
        (ENNReal.add
          (ENNReal.partialSum (fun j => if below : j < n then
              ENNReal.mul (ENNReal.ofReal (1 / ((n : Probability.Real.Construction.Dedekind.selection.Carrier) +
                (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val))))
                (function (values (keys ⟨j, below⟩)))
            else ENNReal.zero) n)
          (ENNReal.mul (ENNReal.ofReal
            ((show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) /
              ((n : Probability.Real.Construction.Dedekind.selection.Carrier) +
                (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val))))
            (lintegral (baseMeaning.kernel ()) function)))) :=
  Exchangeable.CopyUrn.predictive (concentration_positive α) (urn_layered α)
    (urnMeaning.kernel_isProbability _) baseFinite base_isProbability
    (Syntax.FirstOrder.standardBorel (.real .all))
    (fun key table => Exchangeable.CopyUrn.seed_copies (source := Space.discrete Unit)
      natFloor_isFloor (concentration_positive α) baseFinite
      base_isProbability key table () (body_seeded α key table))
    ⟨Probability.Real.Construction.Dedekind.zero, trivial⟩ keys injective x fresh testMeasurable measurable

end Examples.Studies.RecursiveMemo.Paper.Collapse