module

public import Examples.Studies.RecursiveMemo.Collapse
public import Probability.Measure.Exchangeable.CopyUrn.Nested
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Inference.Derive

@[expose] public noncomputable section

/-! Collapse of the recursively memoized `backoff` model. Its keys are a context and an index; the body floors a
uniform seed scaled by `index + α`, copies the entry at that index of its own context when the
floor falls below `index`, and otherwise draws a word from `vocabulary` at the empty context or
reads the entry of the shorter context at `slot`. At each lower table that body is the nested
copy urn's body (`backoff_copies`), so the table is the nested copy urn
(`Exchangeable.CopyUrn.nested_representation`) and the entries of each context at any distinct
indices have one joint law (`backoff_reindex`).

The body is split by its source syntax; its parts are read with `derive`, and the list key's
tree is opened with `unrollKey`, the layer the program's own `match` reads. -/

set_option autoImplicit false
open RePPL Ch Ch.Syntax.Core Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Carrier.Space

namespace Examples.Studies.RecursiveMemo.Paper.Collapse


abbrev BackoffCtx : Ctx := [backoffKey, .arrow backoffKey (.sum .unit Word), .real .positive]
abbrev BackoffSplitCtx : Ctx := .nat :: .real .unitInterval :: BackoffCtx
abbrev BackoffBranchCtx : Ctx := .unit :: BackoffSplitCtx

abbrev backoffRest : Code (.real .unitInterval :: BackoffCtx) .prob Word :=
  bindRest (.real .unitInterval) .prob (ch% promote fail) backoffBody

abbrev backoffSplit : Code BackoffSplitCtx .prob Word :=
  bindRest .nat .prob (ch% promote fail) backoffRest

abbrev backoffCopy : Code BackoffBranchCtx .prob Word :=
  match backoffSplit with
  | .sumCases (left := .unit) (right := .unit) _ first _ => first
  | _ => ch% promote fail

abbrev backoffOther : Code BackoffBranchCtx .prob Word :=
  match backoffSplit with
  | .sumCases (left := .unit) (right := .unit) _ _ second => second
  | _ => ch% promote fail

abbrev UnrollTy : Syntax.Type.Ty := .product .nat (.list .nat)

abbrev backoffFresh : Code (.unit :: BackoffBranchCtx) .prob Word :=
  match backoffOther with
  | .sumCases (left := .unit) (right := .product .nat (.list .nat)) _ first _ => first
  | _ => ch% promote fail

abbrev backoffParent : Code (UnrollTy :: BackoffBranchCtx) .prob Word :=
  match backoffOther with
  | .sumCases (left := .unit) (right := .product .nat (.list .nat)) _ _ second => second
  | _ => ch% promote fail

abbrev BackoffBodyContext : FirstOrderContext BackoffCtx :=
  .cons (Key.firstOrder (.product wordsKey .nat))
    (.cons (.memo (.product wordsKey .nat) (.sum .unit .nat)) (.cons (.real .positive) .nil))
abbrev BackoffSplitContext : FirstOrderContext BackoffSplitCtx :=
  .cons .nat (.cons (.real .unitInterval) BackoffBodyContext)
abbrev BackoffBranchContext : FirstOrderContext BackoffBranchCtx := .cons .unit BackoffSplitContext

theorem backoffFreshMeaning : FirstOrderInterpretation (.cons .unit BackoffBranchContext) .nat backoffFresh := by
  derive

theorem backoffParentMeaning : FirstOrderInterpretation
    (.cons (Key.firstOrder (.product .nat wordsKey)) BackoffBranchContext) .nat backoffParent := by
  derive

theorem backoffCopyMeaning : FirstOrderInterpretation BackoffBranchContext .nat backoffCopy := by
  derive

theorem backoffOtherMeaning : FirstOrderInterpretation BackoffBranchContext .nat backoffOther := by
  derive

theorem backoffSplitMeaning : FirstOrderInterpretation BackoffSplitContext .nat backoffSplit := by
  derive

theorem backoffRestMeaning : FirstOrderInterpretation (.cons (.real .unitInterval) BackoffBodyContext) .nat
    backoffRest := by
  derive

theorem backoffBodyMeaning : FirstOrderInterpretation BackoffBodyContext .nat backoffBody := by
  derive

open Probability Probability.Measure Probability.Real

theorem backoff_body_kernel (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base) key lower set
    (measurable : (Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)).Measurable set) :
    backoffBodyKernel α (key, lower, ()) set =
      lintegral Real.uniform01 (fun seed => backoffRestMeaning.kernel (seed, key, lower, α, ()) set) := by
  unfold backoffBodyKernel
  erw [FirstOrderInterpretation.recursiveBody_apply _ _ _ _ _ _ _ backoffBodyMeaning]
  erw [FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) backoffBodyMeaning backoffRestMeaning]
  erw [FirstOrderInterpretation.kernel_uniform_apply]
  rw [Measure.bind_apply _ _ measurable]
  rfl

theorem vocabularyMeaning : FirstOrderInterpretation FirstOrderContext.nil .nat vocabulary := by
  derive

open scoped Probability.Real.Grind

theorem fresh_vocabulary (ρ : Env Carrier.Base.base (.unit :: BackoffBranchCtx)) set
    (measurable : (Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)).Measurable set) :
    backoffFreshMeaning.kernel ρ set = vocabularyMeaning.kernel () set := by
  erw [FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) backoffFreshMeaning
    (FirstOrderInterpretation.ret rfl)]
  erw [FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) vocabularyMeaning
    (FirstOrderInterpretation.ret rfl)]
  erw [FirstOrderInterpretation.kernel_uniform_apply, FirstOrderInterpretation.kernel_uniform_apply]
  rw [Measure.bind_apply _ _ measurable, Measure.bind_apply _ _ measurable]
  apply lintegral_congr
  intro seed
  erw [FirstOrderInterpretation.kernel_ret_eval (by decide), FirstOrderInterpretation.kernel_ret_eval (by decide)]
  simp only [phrase_eval, Var.get, Syntax.Core.Phrase.eval_rename]
  rfl

abbrev BackoffKey := backoffKey.denote Carrier.Base.base

noncomputable def backoffRankAt (key : BackoffKey) : Nat × Nat := backoffRank.evalV Carrier.Base.base (key, ())


abbrev ListKey := (Syntax.Type.Ty.list Word).denote Carrier.Base.base

noncomputable def unrollKey (context : ListKey) :=
  Syntax.Type.Fields.closeLayer Carrier.Base.base
    (Syntax.Type.Ty.data Syntax.Type.Ty.list.children (Syntax.Type.Ty.list.fields Word))
    (Syntax.Type.Ty.list.fields Word) 0 (Probability.Tree.unroll context)

noncomputable def backoffParentOf (context : ListKey) : Option ListKey :=
  Sum.elim (fun _ => none) (fun pair => some pair.2) (unrollKey context)

noncomputable def backoffSlot (context : ListKey) (i : Nat) : Nat :=
  Sum.elim (fun _ => i) (fun pair => Carrier.Base.natFloor
    (((i : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) *
      Probability.Real.Construction.Dedekind.selection.ofRat 1000) + pair.1) (unrollKey context)

theorem length_unroll (context : ListKey) (pair) (unrolled : unrollKey context = Sum.inr pair) :
    Surface.Derived.List.length Carrier.Base.base Word context =
      Surface.Derived.List.length Carrier.Base.base Word pair.2 + 1 := by
  rw [← Probability.Tree.roll_unroll context]
  unfold unrollKey at unrolled
  generalize Probability.Tree.unroll context = layer at unrolled ⊢
  rcases layer with ⟨⟨ctor, bound⟩, field, kids⟩
  match ctor, bound with
  | 0, _ => cases unrolled
  | 1, _ =>
      cases unrolled
      simp only [Surface.Derived.List.length, Surface.Derived.List.lengthValue, phrase_eval, Var.get]
      rfl
  | _ + 2, bound => exact absurd bound (by intro held; change _ + 2 < 2 at held; omega)

theorem slot_evalV (environment : Env Carrier.Base.base [.nat, .list Word]) :
    slot.evalV Carrier.Base.base environment =
      backoffSlot ((Var.head.tail : Var [.nat, .list Word] (.list Word)).get Carrier.Base.base environment)
        ((Var.head : Var [.nat, .list Word] .nat).get Carrier.Base.base environment) := by
  obtain ⟨i, c, ⟨⟩⟩ := environment
  simp [slot, phrase_eval, Var.get, Surface.Derived.Declared.Term.cases,
    Surface.Derived.Declared.Term.Arms.select]
  unfold backoffSlot unrollKey
  split <;> next _ _ opened => rw [opened]; rfl

theorem backoffRankAt_eq (key : BackoffKey) :
    backoffRankAt key = (Surface.Derived.List.length Carrier.Base.base Word key.1, key.2) := by
  simp [backoffRankAt, backoffRank, phrase_eval, Var.get]

open Classical in
theorem backoff_rest_kernel (α : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base)
    (key : BackoffKey) (table : BackoffKey → Nat) seed set
    (measurable : (Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)).Measurable set) :
    backoffRestMeaning.kernel (seed, key, Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt
      (backoffRankAt key) table, α, ()) set =
      if floorAt α key.2 seed < key.2 then
        (if set (table (key.1, floorAt α key.2 seed)) then ENNReal.one else ENNReal.zero)
      else Sum.elim (fun _ => vocabularyMeaning.kernel () set)
        (fun pair => if set (table (pair.2, backoffSlot key.1 key.2)) then ENNReal.one else ENNReal.zero)
        (unrollKey key.1) := by
  erw [FirstOrderInterpretation.kernel_ret_bind .nat rfl backoffRestMeaning backoffSplitMeaning]
  erw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit backoffSplitMeaning backoffCopyMeaning
    backoffOtherMeaning rfl]
  simp only [phrase_eval, Var.get]
  change (Sum.elim
    (fun value => backoffCopyMeaning.kernel (value, floorAt α key.2 seed, seed, key,
      Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()))
    (fun value => backoffOtherMeaning.kernel (value, floorAt α key.2 seed, seed, key,
      Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()))
    _) set = _
  split
  next truth =>
    have below : floorAt α key.2 seed < key.2 := Nat.blt_eq.mp truth
    rw [ite_eq_left below]
    show backoffCopyMeaning.kernel ((), floorAt α key.2 seed, seed, key,
      Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()) set = _
    erw [FirstOrderInterpretation.kernel_ret_eval (by decide) backoffCopyMeaning]
    rw [Measure.dirac_apply _ _ measurable]
    simp [checkedRead, phrase_eval, Var.get, Kernel.lowerTable, Kernel.WellOrder.lex, Kernel.WellOrder.nat,
      backoffRankAt, below]
  next falsity =>
    have below : ¬floorAt α key.2 seed < key.2 := fun lt => by
      have truth : Nat.blt (floorAt α key.2 seed) key.2 = true := Nat.blt_eq.mpr lt
      have other : Nat.blt (floorAt α key.2 seed) key.2 = false := falsity
      rw [truth] at other
      cases other
    rw [ite_eq_right below]
    show backoffOtherMeaning.kernel ((), floorAt α key.2 seed, seed, key,
      Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()) set = _
    erw [FirstOrderInterpretation.kernel_sumCases_apply .unit (Key.firstOrder (.product .nat wordsKey))
      backoffOtherMeaning backoffFreshMeaning backoffParentMeaning rfl]
    simp only [phrase_eval, Var.get]
    change (Sum.elim
      (fun value => backoffFreshMeaning.kernel (value, (), floorAt α key.2 seed, seed, key,
        Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()))
      (fun value => backoffParentMeaning.kernel (value, (), floorAt α key.2 seed, seed, key,
        Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()))
      (unrollKey key.1)) set = _
    cases unrolled : unrollKey key.1 with
    | inl _ =>
        exact fresh_vocabulary _ set measurable
    | inr pair =>
        show backoffParentMeaning.kernel (pair, (), floorAt α key.2 seed, seed, key,
          Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat) backoffRankAt (backoffRankAt key) table, α, ()) set = _
        erw [FirstOrderInterpretation.kernel_ret_bind (Key.firstOrder (.product .nat wordsKey)) rfl
          backoffParentMeaning (by derive)]
        erw [FirstOrderInterpretation.kernel_ret_bind .nat rfl _ (by derive)]
        erw [FirstOrderInterpretation.kernel_ret_bind (Key.firstOrder wordsKey) rfl _ (by derive)]
        erw [FirstOrderInterpretation.kernel_ret_eval (by decide)]
        rw [Measure.dirac_apply _ _ measurable]
        have opened : Syntax.Type.Fields.closeLayer Carrier.Base.base
            (Syntax.Type.Ty.data Syntax.Type.Ty.list.children (Syntax.Type.Ty.list.fields Word))
            (Syntax.Type.Ty.list.fields Word) 0 (Probability.Tree.unroll key.1) = Sum.inr pair := unrolled
        simp [checkedRead, phrase_eval, Var.get]
        have slotCall : ∀ {ctx : Ctx} (args : Assignment ctx [.nat, .list Word])
            (pure : Pure (slot.call args)) (env : Env Carrier.Base.base ctx),
            (slot.call args).eval Carrier.Base.base pure env =
              backoffSlot
                ((args.get (.tail .head)).evalV Carrier.Base.base env)
                ((args.get .head).evalV Carrier.Base.base env) := fun args pure env => by
          rw [Phrase.eval_eq_evalV]
          exact (congrFun (Phrase.evalV_subst Carrier.Base.base slot args.substitution) env).trans
            (by simp only [JDen.comap, slot_evalV, Substitution.evalV, Var.get_tabulate,
              Assignment.substitution])
        rw [slotCall]
        simp only [Assignment.get_cons_head, Assignment.get_cons_tail, phrase_walk,
          phrase_eval, Var.get]
        have rankLower : (Kernel.WellOrder.lex Kernel.WellOrder.nat Kernel.WellOrder.nat).lt
            (backoffRankAt (pair.2, backoffSlot key.1 key.2)) (backoffRankAt key) := by
          rw [backoffRankAt_eq, backoffRankAt_eq, length_unroll key.1 pair unrolled]
          exact Or.inl (Nat.lt_succ_self _)
        simp only [Kernel.lowerTable_below rankLower]

noncomputable def backoffDepth (context : ListKey) : Nat :=
  Surface.Derived.List.length Carrier.Base.base Word context

theorem backoffRank_nested : backoffRankAt = Exchangeable.CopyUrn.nestedRank backoffDepth :=
  funext fun key => backoffRankAt_eq key

theorem backoff_descends (context up : ListKey) (step : backoffParentOf context = some up) :
    backoffDepth up < backoffDepth context := by
  unfold backoffParentOf at step
  cases unrolled : unrollKey context with
  | inl _ => rw [unrolled] at step; cases step
  | inr pair =>
      rw [unrolled] at step
      cases step
      unfold backoffDepth
      rw [length_unroll context pair unrolled]
      exact Nat.lt_succ_self _

theorem natFloor_natCast (n : Nat) :
    Carrier.Base.natFloor ((n : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) = n := by
  refine (Exchangeable.CopyUrn.floor_eq_iff natFloor_isFloor
    (Exchangeable.CopyUrn.natCast_le_natCast (Nat.zero_le n)) n).mpr ⟨?_, ?_⟩
  · exact (Probability.Real.Construction.Dedekind.ofRat_lt_iff _ _).mpr (by exact_mod_cast Nat.lt_succ_self n)
  · intro below
    have := (Probability.Real.Construction.Dedekind.ofRat_lt_iff _ _).mp below
    exact Rat.lt_irrefl this

theorem natFloor_thousand (i : Nat) :
    Carrier.Base.natFloor (((i : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) *
      Probability.Real.Construction.Dedekind.selection.ofRat 1000) = i * 1000 := by
  have product : ((i : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) *
      Probability.Real.Construction.Dedekind.selection.ofRat 1000 =
      ((i * 1000 : Nat) : Probability.Real.Construction.Dedekind.selection.Carrier) := by
    show Probability.Real.Construction.Dedekind.mul
        (Probability.Real.Construction.Dedekind.selection.ofRat (i : Rat))
        (Probability.Real.Construction.Dedekind.selection.ofRat 1000) =
      Probability.Real.Construction.Dedekind.selection.ofRat ((i * 1000 : Nat) : Rat)
    rw [← Probability.Real.Construction.Dedekind.ofRat_mul]
    congr 1
    push_cast
    rfl
  rw [product, natFloor_natCast]

theorem backoffSlot_injective (context : ListKey) : Function.Injective (backoffSlot context) := by
  intro i j equal
  unfold backoffSlot at equal
  cases opened : unrollKey context with
  | inl _ =>
      rw [opened] at equal
      exact equal
  | inr pair =>
      rw [opened] at equal
      simp only [Sum.elim_inr, natFloor_thousand] at equal
      omega

theorem backoff_allMeasurable (set : Set BackoffKey) :
    (Key.firstOrder (.product wordsKey .nat)).space.Measurable set :=
  Exchangeable.CopyUrn.measurable_of_countable
    ((Syntax.Core.Key.product wordsKey .nat).enumeration Carrier.Base.base).encode
    (Meaning.Space.Countable.encode_injective _)
    (Syntax.FirstOrder.singleton_measurable _) set

abbrev backoffHop := Exchangeable.CopyUrn.hop backoffParentOf backoffSlot

open Classical in
theorem backoff_seed (α : Concentration) (key : BackoffKey) (table : BackoffKey → Nat) seed set
    (measurable : (Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)).Measurable set) :
    backoffRestMeaning.kernel (seed, key, Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat)
      (Exchangeable.CopyUrn.nestedRank backoffDepth) (Exchangeable.CopyUrn.nestedRank backoffDepth key)
        table, α, ()) set =
      vocabularyMeaning.kernel () (Set.preimage (fun value => Kernel.copyResolve
        ((key, Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat)
          (Exchangeable.CopyUrn.nestedRank backoffDepth) (Exchangeable.CopyUrn.nestedRank backoffDepth key)
            table, ()),
          (backoffHop key (Exchangeable.CopyUrn.floorPointer Carrier.Base.natFloor
            (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) key.2 seed), value)))
        set) := by
  rw [← backoffRank_nested, backoff_rest_kernel α key table seed set measurable]
  have vocabularyProbability : (vocabularyMeaning.kernel ()).IsProbability :=
    vocabularyMeaning.kernel_isProbability ()
  have constant : ∀ point : Nat, vocabularyMeaning.kernel ()
      (Set.preimage (fun _ : Nat => point) set) = if set point then ENNReal.one else ENNReal.zero := by
    intro point
    by_cases inside : set point
    · rw [ite_eq_left inside]
      have whole : Set.preimage (fun _ : Nat => point) set = Set.univ :=
        funext fun _ => propext ⟨fun _ => trivial, fun _ => inside⟩
      rw [whole, vocabularyProbability.univ_eq_one]
    · rw [ite_eq_right inside]
      have none : Set.preimage (fun _ : Nat => point) set = Set.empty :=
        funext fun _ => propext ⟨fun held => inside held, fun held => held.elim⟩
      rw [none, Measure.empty_apply]
  by_cases below : floorAt α key.2 seed < key.2
  · rw [ite_eq_left below]
    have pointer : Exchangeable.CopyUrn.floorPointer Carrier.Base.natFloor
        (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) key.2 seed =
        floorAt α key.2 seed := ite_eq_left below
    have hopped : backoffHop key (floorAt α key.2 seed) = (key.1, floorAt α key.2 seed) := by
      show (if floorAt α key.2 seed < key.2 then _ else _) = _
      rw [ite_eq_left below]
    have lower : (Kernel.WellOrder.lex Kernel.WellOrder.nat Kernel.WellOrder.nat).lt
        (backoffRankAt (key.1, floorAt α key.2 seed)) (backoffRankAt key) := by
      rw [backoffRankAt_eq, backoffRankAt_eq]
      exact Or.inr ⟨rfl, below⟩
    rw [pointer, hopped]
    simp only [Kernel.copyResolve, Kernel.lowerTable_below lower, Sum.elim_inr, id]
    exact (constant _).symm
  · rw [ite_eq_right below]
    have pointer : Exchangeable.CopyUrn.floorPointer Carrier.Base.natFloor
        (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) key.2 seed = key.2 :=
      ite_eq_right below
    rw [pointer]
    cases unrolled : unrollKey key.1 with
    | inl _ =>
        have hopped : backoffHop key key.2 = key := by
          show (if (show Nat from key.2) < (show Nat from key.2) then _ else _) = _
          rw [ite_eq_right (Nat.lt_irrefl _)]
          simp only [backoffParentOf, unrolled, Sum.elim_inl]
        rw [hopped]
        simp only [Kernel.copyResolve,
          Kernel.lowerTable_above ((Kernel.WellOrder.lex Kernel.WellOrder.nat Kernel.WellOrder.nat).irrefl _),
          Sum.elim_inl]
        rfl
    | inr pair =>
        have hopped : backoffHop key key.2 = (pair.2, backoffSlot key.1 key.2) := by
          show (if (show Nat from key.2) < (show Nat from key.2) then _ else _) = _
          rw [ite_eq_right (Nat.lt_irrefl _)]
          simp only [backoffParentOf, unrolled, Sum.elim_inr]
        have lower : (Kernel.WellOrder.lex Kernel.WellOrder.nat Kernel.WellOrder.nat).lt
            (backoffRankAt (pair.2, backoffSlot key.1 key.2)) (backoffRankAt key) := by
          rw [backoffRankAt_eq, backoffRankAt_eq, length_unroll key.1 pair unrolled]
          exact Or.inl (Nat.lt_succ_self _)
        rw [hopped]
        simp only [Kernel.copyResolve, Kernel.lowerTable_below lower, Sum.elim_inr, id]
        exact (constant _).symm

theorem backoff_copies (α : Concentration) (key : BackoffKey) (table : BackoffKey → Nat) :
    backoffBodyKernel α (key, Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat)
      (Exchangeable.CopyUrn.nestedRank backoffDepth) (Exchangeable.CopyUrn.nestedRank backoffDepth key)
        table, ()) =
      (Measure.prod (Exchangeable.CopyUrn.urnPointer
          (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) key.2)
        (vocabularyMeaning.kernel ())
        (Measure.SFinite.ofFinite (vocabularyMeaning.kernel_isProbability ()).to_finite)).map
        (fun value => Kernel.copyResolve ((key, Kernel.lowerTable (Kernel.WellOrder.lex .nat .nat)
          (Exchangeable.CopyUrn.nestedRank backoffDepth) (Exchangeable.CopyUrn.nestedRank backoffDepth key)
            table, ()), (backoffHop key value.1, value.2)))
        (Exchangeable.CopyUrn.hopResolve_measurable backoffParentOf backoffSlot key _ ()) :=
  Exchangeable.CopyUrn.seed_resolves natFloor_isFloor (concentration_positive α) _ key.2
    (Exchangeable.CopyUrn.hopResolve_measurable backoffParentOf backoffSlot key _ ())
    fun set measurable => (backoff_body_kernel α key _ set measurable).trans
      (lintegral_congr _ fun seed => backoff_seed α key table seed set measurable)

theorem backoff_layered_nested (α : Concentration) :
    Kernel.IsLayered (Kernel.WellOrder.lex Kernel.WellOrder.nat Kernel.WellOrder.nat)
      (Exchangeable.CopyUrn.nestedRank backoffDepth) (backoffBodyKernel α) () (backoffMeaning.kernel (α, ())) := by
  have law := backoff_layered α
  have sameRank : (fun key => backoffRank.evalV Carrier.Base.base (key, ())) =
      Exchangeable.CopyUrn.nestedRank backoffDepth := backoffRank_nested
  erw [sameRank] at law
  exact law

/-- The entries of one context of `backoff` at any distinct indices have one joint
law. -/
theorem backoff_reindex (α : Concentration) (context : ListKey) {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    (backoffMeaning.kernel (α, ())).map (fun values position => values (context, keys position))
        (Space.pi_reindex (fun _ : BackoffKey => Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat))
          fun position => (context, keys position)) =
      (backoffMeaning.kernel (α, ())).map (fun values position => values (context, other position))
        (Space.pi_reindex (fun _ : BackoffKey => Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat))
          fun position => (context, other position)) := by
  obtain ⟨pointers, fresh, freshFinite, pointersProduct, freshProduct, represented⟩ :=
    Exchangeable.CopyUrn.nested_representation backoffDepth backoffParentOf backoffSlot
      ((Syntax.Core.Key.product wordsKey .nat).enumeration Carrier.Base.base).encode
      (Meaning.Space.Countable.encode_injective _) (concentration_positive α) backoff_allMeasurable
      (backoff_layered_nested α) (backoffMeaning.kernel_isProbability _)
      (Measure.SFinite.ofFinite (vocabularyMeaning.kernel_isProbability ()).to_finite)
      (vocabularyMeaning.kernel_isProbability ()) (Syntax.FirstOrder.standardBorel .nat)
      (backoff_copies α)
  have invariant := Exchangeable.CopyUrn.nested_invariant backoffDepth backoffParentOf backoffSlot
    ((Syntax.Core.Key.product wordsKey .nat).enumeration Carrier.Base.base).encode
    (Meaning.Space.Countable.encode_injective _) backoff_descends backoffSlot_injective
    (concentration_positive α) pointersProduct freshProduct freshFinite context n keys other
    injective otherInjective
  rw [Measure.map_comp _ _ _ _
      (Space.pi_reindex (fun _ : Nat => Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)) keys),
    Measure.map_comp _ _ _ _
      (Space.pi_reindex (fun _ : Nat => Syntax.FirstOrder.space (.nat : Syntax.FirstOrder .nat)) other)]
    at invariant
  rw [represented]
  exact invariant

end Examples.Studies.RecursiveMemo.Paper.Collapse
