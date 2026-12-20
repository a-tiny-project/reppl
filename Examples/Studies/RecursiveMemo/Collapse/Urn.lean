module

public import Examples.Studies.RecursiveMemo.Collapse
public import Probability.Measure.Exchangeable.CopyUrn.Seeded
public import RePPL.Ch.Meaning.Memo.Recursive.Allocate
public import RePPL.Inference.Memo.FetchAttr
public meta import RePPL.Inference.Memo.FetchAttr
meta import RePPL.Ch.Surface.Notation
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public noncomputable section

/-! The urn read through a collapsed fetch. The fetch keeps a store of the entries read so far, the
newest first. A held key returns its value. An unheld key draws one uniform seed, floors it scaled by
`N + α` over the store's `N` values, and copies the value at that position from the store's end, or
calls the Gaussian when the floor reaches `N`; it puts the draw at the key. No other entry is drawn.

Its law is the count predictive (`fetch_law`): a draw from `(α · base + Σ δ_v) / (N + α)`, the seeded
base above the store's values (`Exchangeable.CopyUrn.seededBase`). The table given a store
(`collapsed`) is the seeded urn above the store's values, shown through the store's clamp; at the
empty store it is the urn's table (`collapsed_empty`), and at every key and store the fetch simulates
reading it (`collapsed_square`). So the fetch is supplied for the urn's recursive table
(`urn_supplies`), and `memo_compile` takes it for a client in the namespace that calls `urn` from
the context `[ℝ>0]`, where the call opens to `openedBody` (`urn_opened_supplies`). -/

set_option autoImplicit false

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Binding RePPL.Ch.Meaning.Memo.Recursive
open RePPL.Ch.Meaning.FirstOrder.MemoCache
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
open Probability Probability.QuasiBorel RePPL.Ch.Meaning
open scoped Probability.Real.Grind

namespace Examples.Studies.RecursiveMemo.Paper.Collapse.Urn

open Examples.Studies.RecursiveMemo.Paper.Collapse

abbrev FetchCtx : Ctx := fetchBase [.real .positive] .nat (.real .all)

ch def urnFetch (α : ℝ>0) (state : ℕ × List (ℕ × ℝ)) ⊢ Prob (ℝ × List (ℕ × ℝ)) :=
  match (foldr (fun (entry : ℕ × ℝ) (held : ℝ ⊕ Unit) =>
      if state.1 == entry.1 then inl entry.2 else held) (inr () : ℝ ⊕ Unit) state.2) with
  | inl v => pure (v, state.2)
  | inr _ => do
      let u ← uniform
      let j := natFloor (toReal u * (toReal state.2.length + toReal α))
      let seat := foldr (fun (entry : ℕ × ℝ) (at_ : ℕ × (ℝ ⊕ Unit)) =>
          (at_.1 + 1, if at_.1 == j then inl entry.2 else at_.2))
        (((0 : ℕ), (inr () : ℝ ⊕ Unit)) : ℕ × (ℝ ⊕ Unit)) state.2
      match seat.2 with
      | inl copied => return (copied, (state.1, copied) :: state.2)
      | inr _ => do
          let v ← gaussian (0, 1)
          return (v, (state.1, v) :: state.2)

abbrev SeatTy : Ch.Syntax.Type.Ty := .product .nat (.sum (.real .all) .unit)
abbrev MissCtx : Ctx := .unit :: FetchCtx
abbrev DrawCtx : Ctx := .real .unitInterval :: MissCtx
abbrev PointCtx : Ctx := .nat :: DrawCtx
abbrev SeatCtx : Ctx := SeatTy :: PointCtx

def storeLength {Γ : Ctx} (store : Val Γ (Store .nat (.real .all))) : Val Γ .nat := ch% store.length

abbrev StoreTy : Ch.Syntax.Type.Ty := Store .nat (.real .all)
abbrev OutTy : Ch.Syntax.Type.Ty := .product (.real .all) StoreTy

def pointerValue : Val DrawCtx .nat :=
  ch% α, state, _, u ⊢ natFloor (toReal u * (toReal state.2.length + toReal α))

abbrev seatAt {Γ : Ctx} (store : Val (.nat :: Γ) StoreTy) : Val (.nat :: Γ) SeatTy :=
  ch% index ⊢ foldr (fun (entry : ℕ × ℝ) (seat : ℕ × (ℝ ⊕ Unit)) =>
    (seat.1 + 1, if seat.1 == index then inl entry.2 else seat.2))
    ((0 : ℕ), (inr () : ℝ ⊕ Unit)) store

def seatValue : Val PointCtx SeatTy := seatAt (ch% state, _, _, _ ⊢ state.2)

def copyValue : Val (.real .all :: SeatCtx) OutTy :=
  ch% state, _, _, _, _, copied ⊢ (copied, (state.1, copied) :: state.2)

def freshValue : Val (.real .all :: .unit :: SeatCtx) OutTy :=
  ch% state, _, _, _, _, _, value ⊢ (value, (state.1, value) :: state.2)

abbrev freshCallArgument : Val (.unit :: SeatCtx) Distributions.Normal.Polar.Proposal.parameterType :=
  ch% (0, 1)

abbrev freshCall : Code (.unit :: SeatCtx) .prob (.real .all) := ch% gaussian freshCallArgument

abbrev seatCode : Code SeatCtx .prob OutTy :=
  ch% seat ⊢
    match seat.2 with
    | inl copied => pure copyValue
    | inr _ => do
        let value ← freshCall
        return freshValue

abbrev seatRest : Code PointCtx .prob OutTy :=
  ch% do
    let seat := seatValue
    seatCode
abbrev drawRest : Code DrawCtx .prob OutTy :=
  ch% do
    let index := pointerValue
    seatRest

def missCode : Code MissCtx .prob OutTy :=
  ch% do
    let u ← uniform
    drawRest

def heldValue : Val (.real .all :: FetchCtx) OutTy := ch% state, value ⊢ (value, state.2)

def fetchCode : Code FetchCtx .prob OutTy :=
  ch% state ⊢
    match lookupAt state.1 state.2 with
    | inl value => pure heldValue
    | inr _ => missCode

/-- The surface fetch is the core fetch assembled from its parts. -/
theorem urnFetch_eq : urnFetch = fetchCode := rfl

theorem storeLength_safe {Γ : Ctx} {store : Val Γ StoreTy} (storeSafe : Safe store Measure.Set.univ) :
    Safe (storeLength store) Measure.Set.univ := by
  unfold storeLength
  exact Safe.listFold (by safe) (by safe) storeSafe

theorem storeLength_apply {Γ : Ctx} (store : Val Γ StoreTy) (safe : Safe (storeLength store) Measure.Set.univ)
    (storeSafe : Safe store Measure.Set.univ) (input : (Space.Types.environment Γ).Carrier) :
    Safe.Meaning.meaning (storeLength store) safe input =
      (entries (Safe.Meaning.meaning store storeSafe input)).length := by
  unfold storeLength
  rw [Safe.Values.listFold_apply _ _ _ safe (by safe) (by safe) storeSafe]
  unfold entries
  induction (FirstOrder.List.decode (element := .product .nat (.real .all))
    (Safe.Meaning.meaning store storeSafe input)) with
  | nil => simp (disch := safe) only [meaning_simps]; rfl
  | cons head tail induction =>
      rw [List.foldr_cons, induction]
      simp (disch := safe) only [meaning_simps]
      rfl

/-- The seat a fold of the store reaches at an index, counting from the store's end. -/
def seatFold {β : Type} (index : Nat) (values : List (Nat × β)) : Nat × (β ⊕ Unit) :=
  values.foldr (fun entry seat => (seat.1 + 1, if seat.1 = index then Sum.inl entry.2 else seat.2))
    (0, Sum.inr ())

theorem seatFold_fst {β : Type} (index : Nat) (values : List (Nat × β)) :
    (seatFold index values).1 = values.length := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
      show (seatFold index tail).1 + 1 = tail.length + 1
      rw [induction]

theorem seatFold_cons {β : Type} (index : Nat) (entry : Nat × β) (values : List (Nat × β)) :
    (seatFold index (entry :: values)).2 =
      if values.length = index then Sum.inl entry.2 else (seatFold index values).2 := by
  show (if (seatFold index values).1 = index then _ else _) = _
  rw [seatFold_fst]
  rfl

theorem seatFold_above {β : Type} (index : Nat) (values : List (Nat × β)) (above : values.length ≤ index) :
    (seatFold index values).2 = Sum.inr () := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
      rw [seatFold_cons, ite_eq_right (by simp at above; omega), induction (by simp at above; omega)]

theorem seatFold_below {β : Type} (index : Nat) (values : List (Nat × β)) (below : index < values.length) :
    ∃ value, (seatFold index values).2 = Sum.inl value := by
  induction values with
  | nil => exact absurd below (Nat.not_lt_zero _)
  | cons head tail induction =>
      rw [seatFold_cons]
      by_cases same : tail.length = index
      · exact ⟨head.2, ite_eq_left same⟩
      · rw [ite_eq_right same]
        exact induction (by simp at below; omega)

private theorem seatAt_apply {Γ : Ctx} {store : Val (.nat :: Γ) StoreTy}
    (storeSafe : Safe store Measure.Set.univ) (safe : Safe (seatAt store) Measure.Set.univ)
    (input : (Space.Types.environment (.nat :: Γ)).Carrier) :
    Safe.Meaning.meaning (seatAt store) safe input =
      seatFold input.1 (entries (Safe.Meaning.meaning store storeSafe input)) := by
  unfold seatAt at safe ⊢
  rw [Safe.Values.listFold_apply _ _ _ safe (by safe) (by safe) storeSafe]
  unfold entries seatFold
  congr 1
  · funext head rest
    rw [Safe.Values.lam_apply _ (by safe) (by safe), Safe.Values.lam_apply _ (by safe) (by safe),
      Safe.Rules.pair_apply _ _ (by safe) (by safe) (by safe), Safe.Values.ite_apply _ _ _ (by safe) (by safe) (by safe) (by safe)]
    refine Prod.ext (by simp (disch := safe) only [meaning_simps]; rfl) ?_
    simp (disch := safe) only [meaning_simps]
    show cond (Syntax.Core.BinaryOp.eval Carrier.Base.base .natEq rest.1 input.1) (Sum.inl head.2) rest.2 = _
    by_cases same : rest.1 = input.1
    · rw [ite_eq_left same]
      simp [Syntax.Core.BinaryOp.eval, same]
      rfl
    · rw [ite_eq_right same]
      simp [Syntax.Core.BinaryOp.eval]
      rw [show Nat.beq rest.1 input.1 = false from by cases h : Nat.beq rest.1 input.1 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) same]
      rfl
  · simp (disch := safe) only [meaning_simps]
    rfl

theorem seatValue_apply (safe : Safe seatValue Measure.Set.univ)
    (input : (Space.Types.environment PointCtx).Carrier) :
    Safe.Meaning.meaning seatValue safe input =
      seatFold input.1 (entries input.2.2.2.1.2) := by
  unfold seatValue at safe ⊢
  rw [seatAt_apply (by safe) safe]
  simp (disch := safe) only [meaning_simps]
  rfl

open Probability.Real.Construction.Dedekind in
theorem pointerValue_apply (input : (Space.Types.environment DrawCtx).Carrier) (safe : Safe pointerValue Measure.Set.univ) :
    Safe.Meaning.meaning pointerValue safe input =
      Carrier.Base.natFloor ((show selection.Carrier from input.1.val) * ((((entries input.2.2.1.2).length : Nat) : selection.Carrier) +
        (show selection.Carrier from input.2.2.2.1.val))) := by
  unfold pointerValue at safe ⊢
  rw [Safe.Values.unary_apply _ _ safe (by safe),
    Safe.Values.binary_apply _ _ _ (by safe) (by safe) (by safe),
    Safe.Values.unary_apply _ _ (by safe) (by safe),
    Safe.Values.binary_apply _ _ _ (by safe) (by safe) (by safe),
    Safe.Values.unary_apply _ _ (by safe) (by safe),
    Safe.Values.unary_apply _ _ (by safe) (by safe)]
  have lenEq : Safe.Meaning.meaning
      (storeLength (.projectSecond (.var (.tail (.tail .head))) : Val DrawCtx StoreTy))
      (storeLength_safe (by safe)) input = (entries input.2.2.1.2).length := by
    rw [storeLength_apply _ (storeLength_safe (by safe)) (by safe)]
    simp (disch := safe) only [meaning_simps]
  erw [lenEq]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem copyValue_apply (safe : Safe copyValue Measure.Set.univ)
    (input : (Space.Types.environment (.real .all :: SeatCtx)).Carrier) :
    Safe.Meaning.meaning copyValue safe input =
      (input.1, FirstOrder.List.encode (element := .product .nat (.real .all)) ((input.2.2.2.2.2.1.1, input.1) :: entries input.2.2.2.2.2.1.2)) := by
  unfold copyValue at safe ⊢
  rw [Safe.Rules.pair_apply _ _ safe (by safe) (by safe), Safe.Rules.listCons_apply _ _ (by safe) (by safe) (by safe)]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem freshValue_apply (safe : Safe freshValue Measure.Set.univ)
    (input : (Space.Types.environment (.real .all :: .unit :: SeatCtx)).Carrier) :
    Safe.Meaning.meaning freshValue safe input =
      (input.1, FirstOrder.List.encode (element := .product .nat (.real .all)) ((input.2.2.2.2.2.2.1.1, input.1) :: entries input.2.2.2.2.2.2.1.2)) := by
  unfold freshValue at safe ⊢
  rw [Safe.Rules.pair_apply _ _ safe (by safe) (by safe), Safe.Rules.listCons_apply _ _ (by safe) (by safe) (by safe)]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem heldValue_apply (safe : Safe heldValue Measure.Set.univ)
    (input : (Space.Types.environment (.real .all :: FetchCtx)).Carrier) :
    Safe.Meaning.meaning heldValue safe input = (input.1, input.2.1.2) := by
  unfold heldValue at safe ⊢
  simp (disch := safe) only [meaning_simps]

theorem lookup_apply (safe : Safe (lookupAt (context := FetchCtx) (.projectFirst (.var .head)) (.projectSecond (.var .head)))
      Measure.Set.univ) (input : (Space.Types.environment FetchCtx).Carrier) :
    Safe.Meaning.meaning (lookupAt (context := FetchCtx) (.projectFirst (.var .head)) (.projectSecond (.var .head))) safe input =
      Keyed.cacheRead (entries input.1.2) input.1.1 := by
  rw [RePPL.Ch.Meaning.Memo.Cache.lookupAt_apply _ _ safe (by safe) (by safe) input]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem freshCall_meaning (safe : Safe freshCall Measure.Set.univ)
    (point : (Space.Types.environment (.unit :: SeatCtx)).Carrier) :
    Safe.Meaning.meaning freshCall safe point = Safe.Meaning.meaning base baseMeaning.safe () := by
  have images : ∀ {Δ : Ctx} (argument : Val Δ Distributions.Normal.Polar.Proposal.parameterType),
      Pure argument → ∀ {ty : Ch.Syntax.Type.Ty} (boundVar : Var [Distributions.Normal.Polar.Proposal.parameterType] ty),
        Safe ((Assignment.cons argument Assignment.nil).substitution boundVar) Measure.Set.univ := by
    intro Δ argument pure ty boundVar
    cases boundVar with
    | head => exact Safe.of_pure pure _
    | tail impossible => nomatch impossible
  change Safe.Meaning.meaning
    (gaussian.subst (Assignment.cons freshCallArgument Assignment.nil).substitution) safe point = _
  rw [Safe.Meaning.subst_at gaussian RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe _
      (images freshCallArgument rfl) safe point
      (Safe.Meaning.meaning freshCallArgument (Safe.of_pure rfl _) point, ()) (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail impossible => nomatch impossible)]
  have baseSafe : Safe (gaussian.subst (Assignment.cons baseArgument Assignment.nil).substitution)
      Measure.Set.univ := base_call ▸ baseMeaning.safe
  have right := Safe.Meaning.subst_at gaussian RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe _
      (images baseArgument rfl) baseSafe ()
      (Safe.Meaning.meaning freshCallArgument (Safe.of_pure rfl _) point, ()) (fun boundVar => by
        cases boundVar with
        | head =>
            change Safe.Meaning.meaning baseArgument (Safe.of_pure rfl _) () =
              Safe.Meaning.meaning freshCallArgument (Safe.of_pure rfl _) point
            simp (disch := safe) only [freshCallArgument, baseArgument, meaning_simps]
        | tail impossible => nomatch impossible)
  exact right.symm

theorem base_lawMeasure :
    FirstOrder.Values.lawMeasure .prob (.real .all) (Safe.Meaning.meaning base baseMeaning.safe ()) =
      baseMeaning.kernel () :=
  (Safe.FirstOrder.FirstOrderInterpretation.kernel_apply baseMeaning ()).symm

theorem uniform_lawMeasure {Γ : Ctx} (safe : Safe (Phrase.prim (context := Γ) .uniform .argsNil) Measure.Set.univ)
    (point : (Space.Types.environment Γ).Carrier) :
    FirstOrder.Values.lawMeasure .prob (.real .unitInterval) (Safe.Meaning.meaning _ safe point) =
      Probability.Measure.Real.uniform01 := by
  rw [FirstOrder.Values.lawMeasure_eq, Safe.Rules.prim_apply .uniform .argsNil safe Safe.argsNil]
  exact Space.Primitive.uniformLaw_toGiry

abbrev ParamsTy : Ch.Syntax.Type.Ty := .product .nat (.product (.arrow .nat SeatTy) (Masked .nat (.real .all)))

def seatsValue : Val [StoreTy] (.arrow .nat SeatTy) :=
  ch% store ⊢ fun (index : ℕ) => seatAt store

def paramsValue : Val [StoreTy] ParamsTy :=
  ch% store ⊢ (storeLength store, seatsValue, clampCode .nat)

theorem paramsValue_safe : Safe paramsValue Measure.Set.univ :=
  Safe.pair (storeLength_safe (Safe.var _)) (Safe.pair (by unfold seatsValue; safe) (clampCode_safe .nat))

theorem seatsValue_apply (safe : Safe seatsValue Measure.Set.univ) (input : (Space.Types.environment [StoreTy]).Carrier)
    (index : Nat) :
    Safe.Meaning.meaning seatsValue safe input index = seatFold index (entries input.1) := by
  unfold seatsValue at safe ⊢
  rw [Safe.Values.lam_apply _ safe (by safe)]
  rw [seatAt_apply (by safe)]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem paramsValue_apply (store : (Space.Types.space StoreTy).Carrier) :
    Safe.Meaning.meaning paramsValue paramsValue_safe (store, ()) =
      ((entries store).length, (Safe.Meaning.meaning seatsValue (by unfold seatsValue; safe) (store, ()), clamp .nat store)) := by
  unfold paramsValue
  rw [Safe.Rules.pair_apply _ _ paramsValue_safe (storeLength_safe (Safe.var _)) (Safe.pair (by unfold seatsValue; safe) (clampCode_safe .nat)),
    Safe.Rules.pair_apply _ _ (Safe.pair (by unfold seatsValue; safe) (clampCode_safe .nat)) (by unfold seatsValue; safe) (clampCode_safe .nat),
    storeLength_apply _ _ (Safe.var _)]
  simp (disch := safe) only [meaning_simps]
  rfl

abbrev paramEvidence : Syntax.FirstOrder ParamsTy :=
  .product .nat (.product (.memo .nat (.product .nat (.sum (.real .all) .unit))) (.memo .nat (.sum .unit (.real .all))))

section Realize

open Probability.Measure.Exchangeable.CopyUrn
open Probability.Measure (MeasurableMap)

abbrev realSpace : Probability.Measure.Space ((Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base) :=
  Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all))

abbrev tableEvidence : Syntax.FirstOrder (.arrow .nat (.real .all)) := .memo .nat (.real .all)

/-- A value the seeds read past their end; the seeded urn never reads it. -/
def zeroValue : (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base :=
  ⟨Probability.Real.Construction.Dedekind.zero, trivial⟩

/-- The seeded urn's input from a store's parameters: its length, its values by position from its
end, and its clamp. -/
def heldInput (params : ParamsTy.denote Carrier.Base.base) :
    (Nat × (Nat → (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base)) ×
      Probability.Measure.Kernel.Masked Nat ((Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base) :=
  ((params.1, fun index => Sum.elim id (fun _ => zeroValue) (params.2.1 index).2), params.2.2)

theorem heldInput_measurable : MeasurableMap paramEvidence.space (HeldSource realSpace) heldInput := by
  refine Probability.Measure.Space.pair_measurable (Probability.Measure.Space.pair_measurable
    (Probability.Measure.Space.first_measurable _ _) ?_)
    (MeasurableMap.comp (Probability.Measure.Space.second_measurable _ _) (Probability.Measure.Space.second_measurable _ _))
  refine Probability.Measure.Space.pi_measurable fun index => ?_
  exact MeasurableMap.comp (MeasurableMap.sum_elim (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))
    (MeasurableMap.comp (Probability.Measure.Space.second_measurable _ _)
      (MeasurableMap.comp (Probability.Measure.Space.coordinate_measurable
          (fun _ : Nat => (Syntax.FirstOrder.product .nat (.sum (.real .all) .unit) :
            Syntax.FirstOrder (.product .nat (.sum (.real .all) .unit))).space) index)
        (MeasurableMap.comp (Probability.Measure.Space.first_measurable _ _) (Probability.Measure.Space.second_measurable _ _))))

variable (α : Concentration)

noncomputable abbrev urnHeld := heldTable (concentration_positive α) baseFinite base_isProbability
  (Syntax.FirstOrder.standardBorel (.real .all))

/-- The urn's table given a store, as a probability law: the seeded urn above the store's values,
shown through its clamp. -/
noncomputable def collapsedLaw : Hom (Space.Types.space StoreTy) (Space.Monad.laws .prob (Space.Types.space (.arrow .nat (.real .all)))) :=
  Hom.comp (QuasiBorel.Probability.map (Space.Comparison.ofAtomic tableEvidence))
    (Hom.comp (QuasiBorel.Probability.StandardBorel.ofGiryHom tableEvidence.standardBorel)
      (Hom.comp (Hom.ofMeasurable (Probability.Measure.Giry.ofKernel_measurable (urnHeld α)
          (heldTable_probability _ _ _ _)))
        (Hom.comp (Hom.ofMeasurable heldInput_measurable)
          (Hom.comp (Space.Comparison.toAtomic paramEvidence)
            (Hom.comp (Safe.Meaning.meaning paramsValue paramsValue_safe)
              (Space.pair (Hom.identity _) (Hom.constant _ _ ())))))))

/-- The urn's table given a store. -/
noncomputable def collapsed : Hom (Space.Types.space StoreTy) (SFinite.object (Space.Types.space (.arrow .nat (.real .all)))) :=
  Hom.comp (Space.Monad.Laws.embed .prob _) (collapsedLaw α)

/-- The seeded urn's input a store gives. -/
noncomputable def storeInput (store : (Space.Types.space StoreTy).Carrier) :=
  heldInput (Space.Comparison.toAtomic paramEvidence (Safe.Meaning.meaning paramsValue paramsValue_safe (store, ())))

theorem collapsedLaw_lawMeasure (store : (Space.Types.space StoreTy).Carrier) :
    FirstOrder.Values.lawMeasure .prob tableEvidence (collapsedLaw α store) = urnHeld α (storeInput store) := by
  have inverse : Hom.comp (Space.Comparison.toAtomic tableEvidence) (Space.Comparison.ofAtomic tableEvidence) =
      Hom.identity _ := Hom.ext (Space.Comparison.toAtomic_ofAtomic tableEvidence)
  show (QuasiBorel.Probability.StandardBorel.toGiry tableEvidence.standardBorel
    ((Hom.comp (QuasiBorel.Probability.map (Space.Comparison.toAtomic tableEvidence))
      (QuasiBorel.Probability.map (Space.Comparison.ofAtomic tableEvidence)))
        (QuasiBorel.Probability.StandardBorel.ofGiry tableEvidence.standardBorel
          (Probability.Measure.Giry.ofKernel (urnHeld α) (heldTable_probability _ _ _ _) (storeInput store))))).val = _
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
  show (QuasiBorel.Probability.StandardBorel.toGiry tableEvidence.standardBorel
    (QuasiBorel.Probability.StandardBorel.ofGiry tableEvidence.standardBorel
      (Probability.Measure.Giry.ofKernel (urnHeld α) (heldTable_probability _ _ _ _) (storeInput store)))).val = _
  rw [QuasiBorel.Probability.StandardBorel.toGiry_ofGiry]
  rfl

theorem lintegral_collapsed (store : (Space.Types.space StoreTy).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space (.arrow .nat (.real .all))) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    Probability.Measure.lintegral (collapsed α store).val (fun table => (kernel table).val set) =
      Probability.Measure.lintegral (urnHeld α (storeInput store))
        (fun table => (kernel (Space.Comparison.ofAtomic tableEvidence table)).val set) := by
  rw [show collapsed α store = Space.Monad.Laws.embed .prob _ (collapsedLaw α store) from rfl,
    FirstOrder.Values.lintegral_embed tableEvidence _ kernel measurable, collapsedLaw_lawMeasure]
  rfl

theorem collapsed_probability (store : (Space.Types.space StoreTy).Carrier) :
    (collapsed α store).val.IsProbability :=
  SFinite.ofProbability_probability _

/-- The seeds a list of entries gives, by position from its end. -/
def seedsOf (values : List (Nat × (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base)) (index : Nat) :
    (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base :=
  Sum.elim id (fun _ => zeroValue) (seatFold index values).2

theorem storeInput_apply (store : (Space.Types.space StoreTy).Carrier) :
    storeInput store = (((entries store).length, seedsOf (entries store)),
      Space.Comparison.toAtomic (.memo .nat (.sum .unit (.real .all))) (clamp .nat store)) := by
  unfold storeInput heldInput
  rw [paramsValue_apply]
  refine Prod.ext (Prod.ext rfl (funext fun index => ?_)) rfl
  show Sum.elim id (fun _ => zeroValue) (Space.Comparison.toAtomic (.product .nat (.sum (.real .all) .unit))
    (Safe.Meaning.meaning seatsValue (by unfold seatsValue; safe) (store, ()) index)).2 = _
  rw [seatsValue_apply]
  show Sum.elim id (fun _ => zeroValue) (Space.Comparison.toAtomic (.product .nat (.sum (.real .all) .unit))
    (seatFold index (entries store))).2 = Sum.elim id (fun _ => zeroValue) (seatFold index (entries store)).2
  generalize seatFold index (entries store) = seat
  obtain ⟨count, found⟩ := seat
  cases found <;> rfl

theorem seedsOf_cons (entry : Nat × (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base)
    (values : List (Nat × (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base)) :
    seedsOf (entry :: values) = extendSeeds values.length (seedsOf values) entry.2 := by
  funext index
  unfold seedsOf extendSeeds
  rw [seatFold_cons]
  by_cases same : index = values.length
  · rw [ite_eq_left same.symm, ite_eq_left same]
    rfl
  · rw [ite_eq_right (fun equal => same equal.symm), ite_eq_right same]

theorem showAt_pin {β : Type} (held : Probability.Measure.Kernel.Masked Nat β) (key : Nat) (value : β) :
    showAt held key value = Probability.Measure.Kernel.Residual.pin key value held := by
  funext other
  unfold showAt Probability.Measure.Kernel.Residual.pin
  by_cases same : other = key
  · rw [ite_eq_left same, ite_eq_left same]
  · rw [ite_eq_right same, ite_eq_right same]

theorem storeInput_cons (store : (Space.Types.space StoreTy).Carrier) (key : Nat)
    (value : (Space.Types.space (.real .all)).Carrier) :
    storeInput (FirstOrder.List.encode (element := .product .nat (.real .all)) ((key, value) :: entries store)) =
      (((entries store).length + 1, extendSeeds (entries store).length (seedsOf (entries store)) value),
        showAt (storeInput store).2 key value) := by
  rw [storeInput_apply, storeInput_apply, showAt_pin]
  unfold entries
  rw [FirstOrder.List.decode_encode]
  refine Prod.ext (Prod.ext rfl (seedsOf_cons _ _)) ?_
  exact toAtomic_clamp_cons .nat (.real .all) store key value

theorem copyValue_safe : Safe copyValue Measure.Set.univ := by unfold copyValue; safe

theorem freshValue_safe : Safe freshValue Measure.Set.univ := by unfold freshValue; safe

theorem freshCall_safe : Safe freshCall Measure.Set.univ :=
  RePPL.Ch.Meaning.Safe.subst gaussian _ (fun boundVar => by
    cases boundVar with
    | head => exact Safe.of_pure rfl _
    | tail impossible => nomatch impossible) RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe

theorem seatCode_safe : Safe seatCode Measure.Set.univ :=
  Safe.sumCases (Safe.projectSecond (Safe.var _))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret copyValue_safe))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.bind freshCall_safe (Safe.ret freshValue_safe)))

/-- A store with an entry put before it. -/
noncomputable def consStore (point : Nat) (store : (Space.Types.space StoreTy).Carrier)
    (value : (Space.Types.space (.real .all)).Carrier) : (Space.Types.space StoreTy).Carrier :=
  FirstOrder.List.encode (element := .product .nat (.real .all)) ((point, value) :: entries store)

theorem tail_bind (point : (Space.Types.environment SeatCtx).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (SFinite.bind (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning seatCode seatCode_safe point)) kernel).val set =
      Sum.elim (fun copied => (kernel (copied, consStore point.2.2.2.2.1.1 point.2.2.2.2.1.2 copied)).val set)
        (fun _ => Probability.Measure.lintegral (baseMeaning.kernel ()) (fun value =>
          (kernel (Space.Comparison.ofAtomic (.real .all) value,
            consStore point.2.2.2.2.1.1 point.2.2.2.2.1.2 (Space.Comparison.ofAtomic (.real .all) value))).val set))
        point.1.2 := by
  rw [Safe.Meaning.sumCases_everywhere _ _ _ seatCode_safe (Safe.projectSecond (Safe.var _)) (Safe.ret copyValue_safe)
    (Safe.bind freshCall_safe (Safe.ret freshValue_safe)), Space.Operations.sumCases_apply]
  simp (disch := safe) only [meaning_simps]
  obtain ⟨⟨count, found⟩, rest⟩ := point
  cases found with
  | inl copied =>
      show (SFinite.bind (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.ret copyValue) (Safe.ret copyValue_safe) (copied, _))) kernel).val set = _
      rw [RePPL.Ch.Meaning.Memo.Translate.Sound.ret_embed _ _ copyValue_safe, SFinite.pure_bind, copyValue_apply]
      rfl
  | inr nothing =>
      show (SFinite.bind (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.bind freshCall (.ret freshValue)) (Safe.bind freshCall_safe (Safe.ret freshValue_safe)) (nothing, _))) kernel).val set = _
      erw [Safe.Meaning.bind_embed_everywhere _ _ (Safe.bind freshCall_safe (Safe.ret freshValue_safe)) freshCall_safe
        (Safe.ret freshValue_safe)]
      rw [SFinite.bind_assoc, SFinite.bind_val,
        Probability.Measure.Measure.bind_apply _ _ (by exact measurable)]
      simp only [SFinite.toKernel_apply]
      rw [FirstOrder.Values.lintegral_embed (.real .all) _ _ measurable, freshCall_meaning, base_lawMeasure]
      refine Probability.Measure.lintegral_congr _ fun value => ?_
      show (SFinite.bind (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.ret freshValue) (Safe.ret freshValue_safe)
        (Space.Comparison.ofAtomic (.real .all) value, nothing, (count, Sum.inr nothing), rest))) kernel).val set = _

      rw [RePPL.Ch.Meaning.Memo.Translate.Sound.ret_embed _ _ freshValue_safe, SFinite.pure_bind, freshValue_apply]
      rfl

theorem pointerValue_safe : Safe pointerValue Measure.Set.univ := by unfold pointerValue; safe
theorem seatValue_safe : Safe seatValue Measure.Set.univ := by unfold seatValue; safe
theorem seatRest_safe : Safe seatRest Measure.Set.univ := Safe.bind (Safe.ret seatValue_safe) seatCode_safe
theorem drawRest_safe : Safe drawRest Measure.Set.univ := Safe.bind (Safe.ret pointerValue_safe) seatRest_safe
theorem missCode_safe : Safe missCode Measure.Set.univ := Safe.bind (by safe) drawRest_safe

theorem missCode_eq : missCode = .bind (.prim .uniform .argsNil) drawRest := rfl

/-- What a continuation sees after the fetch puts a value at the store's key. -/
noncomputable abbrev afterPut {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain)) (set : Probability.Measure.Set codomain.Carrier)
    (key : Nat) (store : (Space.Types.space StoreTy).Carrier) (value : (Space.Types.space (.real .all)).Carrier) :
    Probability.Real.ENNReal :=
  (kernel (value, consStore key store value)).val set

theorem miss_seat (point : (Space.Types.environment MissCtx).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (SFinite.bind (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning missCode missCode_safe point)) kernel).val set =
      Probability.Measure.lintegral Probability.Measure.Real.uniform01 (fun seed =>
        Sum.elim (afterPut kernel set point.2.1.1 point.2.1.2)
          (fun _ => Probability.Measure.lintegral (baseMeaning.kernel ()) (fun value =>
            afterPut kernel set point.2.1.1 point.2.1.2 (Space.Comparison.ofAtomic (.real .all) value)))
          (seatFold (floorAt point.2.2.1 (entries point.2.1.2).length seed) (entries point.2.1.2)).2) := by
  erw [Safe.Meaning.bind_embed_everywhere (.prim .uniform .argsNil) drawRest missCode_safe (by safe) drawRest_safe]
  rw [SFinite.bind_assoc, SFinite.bind_val, Probability.Measure.Measure.bind_apply _ _ (by exact measurable)]
  simp only [SFinite.toKernel_apply]
  rw [FirstOrder.Values.lintegral_embed (.real .unitInterval) _ _ measurable, uniform_lawMeasure]
  refine Probability.Measure.lintegral_congr _ fun seed => ?_
  simp only [Hom.comp_apply]
  change (SFinite.bind _ kernel).val set = _
  erw [Safe.Meaning.bind_embed_everywhere (.ret pointerValue) seatRest drawRest_safe (Safe.ret pointerValue_safe) seatRest_safe]
  rw [RePPL.Ch.Meaning.Memo.Translate.Sound.ret_embed _ _ pointerValue_safe, SFinite.bind_assoc, SFinite.pure_bind]
  simp only [Hom.comp_apply]
  change (SFinite.bind _ kernel).val set = _
  erw [Safe.Meaning.bind_embed_everywhere (.ret seatValue) seatCode seatRest_safe (Safe.ret seatValue_safe) seatCode_safe]
  rw [RePPL.Ch.Meaning.Memo.Translate.Sound.ret_embed _ _ seatValue_safe, SFinite.bind_assoc, SFinite.pure_bind]
  simp only [Hom.comp_apply]
  change (SFinite.bind _ kernel).val set = _
  rw [tail_bind _ kernel measurable, seatValue_apply, pointerValue_apply]
  rfl

def putValue : Val [.real .all, .nat, StoreTy] OutTy := ch% store, key, v ⊢ (v, (key, v) :: store)

theorem putValue_safe : Safe putValue Measure.Set.univ := by unfold putValue; safe

theorem putValue_apply (key : Nat) (store : (Space.Types.space StoreTy).Carrier)
    (value : (Space.Types.space (.real .all)).Carrier) :
    Safe.Meaning.meaning putValue putValue_safe (value, key, store, ()) = (value, consStore key store value) := by
  unfold putValue
  rw [Safe.Rules.pair_apply _ _ (by safe) (by safe) (by safe), Safe.Rules.listCons_apply _ _ (by safe) (by safe) (by safe)]
  simp (disch := safe) only [meaning_simps]
  rfl

theorem afterPut_measurable {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    (key : Nat) (store : (Space.Types.space StoreTy).Carrier) :
    Probability.Measure.ENNRealMeasurable (Syntax.FirstOrder.space (.real .all : Syntax.FirstOrder (.real .all)))
      (fun value => afterPut kernel set key store (Space.Comparison.ofAtomic (.real .all) value)) := by
  have read := FirstOrder.Values.atomic_measurable (.real .all)
    (Hom.comp (Hom.comp kernel (Hom.comp (Safe.Meaning.meaning putValue putValue_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ (Space.Types.environment [.nat, StoreTy]) (key, store, ())))))
      (Space.Comparison.ofAtomic (.real .all))) measurable
  refine (congrArg _ (funext fun value => ?_)).mp read
  show (kernel (Safe.Meaning.meaning putValue putValue_safe (Space.Comparison.ofAtomic (.real .all) value, key, store, ()))).val set = _
  rw [putValue_apply]

theorem seat_pointer (α : Concentration) (values : List (Nat × (Space.Types.space (.real .all)).Carrier))
    (copy : (Space.Types.space (.real .all)).Carrier → Probability.Real.ENNReal) (fresh : Probability.Real.ENNReal)
    (seed : Probability.Measure.Real.UnitInterval) :
    Sum.elim copy (fun _ => fresh) (seatFold (floorAt α values.length seed) values).2 =
      (fun j => if j < values.length then copy (seedsOf values j) else fresh)
        (Probability.Measure.Exchangeable.CopyUrn.floorPointer Carrier.Base.natFloor
          (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) values.length seed) := by
  have pointer : Probability.Measure.Exchangeable.CopyUrn.floorPointer Carrier.Base.natFloor
      (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) values.length seed =
      if floorAt α values.length seed < values.length then floorAt α values.length seed else values.length := rfl
  rw [pointer]
  by_cases inside : floorAt α values.length seed < values.length
  · rw [ite_eq_left inside]
    show _ = if floorAt α values.length seed < values.length then _ else _
    rw [ite_eq_left inside]
    obtain ⟨value, found⟩ := seatFold_below _ values inside
    unfold seedsOf
    rw [found]
    rfl
  · rw [ite_eq_right inside]
    show _ = if values.length < values.length then _ else _
    rw [ite_eq_right (Nat.lt_irrefl _), seatFold_above _ values (Nat.le_of_not_lt inside)]
    rfl

/-- On a miss, the fetch draws the store's key from the seeded base above the store's values. -/
theorem miss_law (α : Concentration) (key : Nat) (store : (Space.Types.space StoreTy).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (SFinite.bind (Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning missCode missCode_safe ((), (key, store), α, ()))) kernel).val set =
      Probability.Measure.lintegral
        (seededBase (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val) (baseMeaning.kernel ())
          (entries store).length (seedsOf (entries store)))
        (fun value => afterPut kernel set key store (Space.Comparison.ofAtomic (.real .all) value)) := by
  rw [miss_seat _ kernel measurable]
  refine (Probability.Measure.lintegral_congr _ fun seed => seat_pointer α (entries store) _ _ seed).trans ?_
  refine Eq.trans (Probability.Measure.lintegral_map _ _
      (Probability.Measure.Exchangeable.CopyUrn.pointer_measurable natFloor_isFloor (concentration_positive α) _)
      (integrand := fun j => if j < (entries store).length then
          afterPut kernel set key store (Space.Comparison.ofAtomic (.real .all) (seedsOf (entries store) j))
        else Probability.Measure.lintegral (baseMeaning.kernel ()) (fun value =>
          afterPut kernel set key store (Space.Comparison.ofAtomic (.real .all) value)))
      (fun _ => Probability.Measure.Space.discrete_measurable _)).symm ?_
  rw [Probability.Measure.Exchangeable.CopyUrn.uniform_pointer natFloor_isFloor (concentration_positive α)]
  exact lintegral_urnPointer_seeded (concentration_positive α) _ _ _ (afterPut_measurable kernel measurable key store)

theorem heldValue_safe : Safe heldValue Measure.Set.univ := by unfold heldValue; safe

theorem lookupCode_safe : Safe (lookupAt (context := FetchCtx) (.projectFirst (.var .head)) (.projectSecond (.var .head)))
    Measure.Set.univ := RePPL.Ch.Meaning.Memo.Cache.lookupAt_safe (by safe) (by safe)

theorem fetchCode_safe : Safe fetchCode Measure.Set.univ :=
  Safe.sumCases lookupCode_safe (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret heldValue_safe))
    (Safe.safe_restrict _ (fun _ _ => trivial) missCode_safe)

/-- The fetch's law: a held key returns its value and leaves the store, and an unheld key draws
from the seeded base above the store's values and puts the draw at the key. -/
theorem fetch_law (α : Concentration) (key : Nat) (store : (Space.Types.space StoreTy).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space OutTy) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (SFinite.bind (Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning fetchCode fetchCode_safe ((key, store), α, ()))) kernel).val set =
      Sum.elim (fun value => (kernel (value, store)).val set)
        (fun _ => Probability.Measure.lintegral
          (seededBase (show Probability.Real.Construction.Dedekind.selection.Carrier from α.val)
            (baseMeaning.kernel ()) (entries store).length (seedsOf (entries store)))
          (fun value => afterPut kernel set key store (Space.Comparison.ofAtomic (.real .all) value)))
        (Keyed.cacheRead (entries store) key) := by
  erw [Safe.Meaning.sumCases_everywhere _ _ _ fetchCode_safe lookupCode_safe (Safe.ret heldValue_safe) missCode_safe]
  rw [Space.Operations.sumCases_apply, lookup_apply]
  cases Keyed.cacheRead (entries store) key with
  | inl value =>
      show (SFinite.bind (Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning (Code.ret heldValue) (Safe.ret heldValue_safe) (value, (key, store), α, ()))) kernel).val set = _
      rw [RePPL.Ch.Meaning.Memo.Translate.Sound.ret_embed _ _ heldValue_safe, SFinite.pure_bind,
        heldValue_apply]
      rfl
  | inr nothing =>
      exact miss_law α key store kernel measurable

abbrev urnCarried := RePPL.Ch.Meaning.Memo.Recursive.carried .nat (.real .all)

theorem clamp_nat (store : (Space.Types.space StoreTy).Carrier) (point : Nat) :
    clamp .nat store point =
      Sum.elim (fun held => Sum.inr held) (fun _ => Sum.inl ()) (Keyed.cacheRead (entries store) point) := by
  rw [clamp_apply]
  congr

theorem storeInput_held (store : (Space.Types.space StoreTy).Carrier) {point : Nat}
    {value : (Space.Types.space (.real .all)).Carrier}
    (read : Keyed.cacheRead (entries store) point = Sum.inl value) :
    (storeInput store).2 point = Sum.inr value := by
  rw [storeInput_apply]
  show Space.Comparison.toAtomic (.sum .unit (.real .all)) (clamp .nat store point) = _
  have shown := clamp_nat store point
  rw [read] at shown
  rw [shown]
  rfl

theorem storeInput_hidden (store : (Space.Types.space StoreTy).Carrier) {point : Nat}
    (read : Keyed.cacheRead (entries store) point = Sum.inr ()) :
    (storeInput store).2 point = Sum.inl () := by
  rw [storeInput_apply]
  show Space.Comparison.toAtomic (.sum .unit (.real .all)) (clamp .nat store point) = _
  have shown := clamp_nat store point
  rw [read] at shown
  rw [shown]
  rfl

theorem cacheRead_decide {β : Type} (first second : DecidableEq Nat) :
    ∀ (cache : List (Nat × β)) (key : Nat),
      @Keyed.cacheRead Nat first β cache key = @Keyed.cacheRead Nat second β cache key
  | [], _ => rfl
  | entry :: rest, key => by
      show @ite _ (key = entry.1) (first key entry.1) (Sum.inl entry.2) (@Keyed.cacheRead Nat first β rest key) =
        @ite _ (key = entry.1) (second key entry.1) (Sum.inl entry.2) (@Keyed.cacheRead Nat second β rest key)
      rw [cacheRead_decide first second rest key]
      by_cases same : key = entry.1
      · exact (ite_eq_left same).trans (ite_eq_left same).symm
      · exact (ite_eq_right same).trans (ite_eq_right same).symm

theorem cons_extends (store : (Space.Types.space StoreTy).Carrier) {point : Nat}
    (hidden : Keyed.cacheRead (entries store) point = Sum.inr ()) (value : (Space.Types.space (.real .all)).Carrier) :
    Keyed.cacheExtends (entries store) (entries (consStore point store value)) := by
  intro other held read
  unfold consStore entries
  rw [FirstOrder.List.decode_encode]
  show (if other = point then Sum.inl value else Keyed.cacheRead (entries store) other) = _
  have apart : other ≠ point := by
    intro same
    subst same
    rw [hidden] at read
    cases read
  rw [ite_eq_right apart]
  exact read

theorem collapsed_measurable {codomain : Space SFinite.realSource}
    (continuation : Hom (Space.product (Space.Types.space (.real .all)) (Space.Types.space (.arrow .nat (.real .all))))
      (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    (read : Hom (Space.Types.space (.arrow .nat (.real .all))) (Space.Types.space (.real .all))) :
    Probability.Measure.ENNRealMeasurable tableEvidence.space (fun table =>
      (continuation (read (Space.Comparison.ofAtomic tableEvidence table),
        Space.Comparison.ofAtomic tableEvidence table)).val set) :=
  FirstOrder.Values.atomic_measurable tableEvidence
    (Hom.comp (Hom.comp continuation (Space.pair read (Hom.identity _))) (Space.Comparison.ofAtomic tableEvidence))
    measurable

theorem bind_collapsed (α : Concentration) (store : (Space.Types.space StoreTy).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space (.arrow .nat (.real .all))) (SFinite.object codomain))
    {set : Probability.Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (SFinite.bind (collapsed α store) kernel).val set =
      Probability.Measure.lintegral (urnHeld α (storeInput store))
        (fun table => (kernel (Space.Comparison.ofAtomic tableEvidence table)).val set) := by
  rw [SFinite.bind_val, Probability.Measure.Measure.bind_apply _ _ (by exact measurable)]
  simp only [SFinite.toKernel_apply]
  exact lintegral_collapsed α store kernel measurable

theorem read_relabel {held : Probability.Measure.Kernel.Masked Nat ((Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base)}
    {point : Nat} {value : (Space.Types.space (.real .all)).Carrier} (shown : held point = Sum.inr value)
    (values : Nat → (Ch.Syntax.Type.Ty.real .all).denote Carrier.Base.base) :
    RePPL.Ch.Meaning.Memo.Translate.Typed.Called.readingAt (carried := urnCarried) point
      (Space.Comparison.ofAtomic tableEvidence (relabel held values)) = value :=
  relabel_shown held shown values

/-- The fetch at a key simulates reading the collapsed table there. -/
theorem collapsed_square (α : Concentration) (point : Nat) (store : (Space.Types.space StoreTy).Carrier) :
    Simulate.Square Simulate.Observation.equal (collapsed α) storeWorld
      (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _) (RePPL.Ch.Meaning.Memo.Translate.Typed.Called.readingAt (carried := urnCarried) point))
      (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp (Safe.Meaning.meaning fetchCode fetchCode_safe)
        (Space.pair (Space.pair (Hom.constant _ _ point) (Hom.identity _)) (Hom.constant _ _ (α, ())))))
      store := by
  intro Observed continuation continuation' related
  rw [sourceRun_read]
  unfold Simulate.targetRun
  refine SFinite.Law.ext (Probability.Measure.Measure.ext fun set measurable => ?_)
  rw [bind_collapsed α store _ measurable]
  show _ = (SFinite.bind (Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning fetchCode fetchCode_safe ((point, store), α, ()))) continuation').val set
  rw [fetch_law α point store continuation' measurable]
  have constant : ∀ value : (Space.Types.space (.real .all)).Carrier,
      Hom.constant (Space.Types.space (.arrow .nat (.real .all))) _ value =
        Hom.comp (Space.first _ _) (Space.pairLeft _ _ value) := fun _ => Hom.ext fun _ => rfl
  have reading := collapsed_measurable continuation measurable
    (RePPL.Ch.Meaning.Memo.Translate.Typed.Called.readingAt (carried := urnCarried) point)
  have fixed := fun value => collapsed_measurable continuation measurable (Hom.constant _ _ value)
  cases read : Keyed.cacheRead (entries store) point with
  | inl value =>
      have shown := storeInput_held store read
      refine Eq.trans ?_ (congrArg (fun law => law.val set)
        (related (Hom.constant _ _ value) value store (storeWorld.refl store) (constant value)))
      rw [bind_collapsed α store _ measurable]
      exact lintegral_heldTable_congr _ _ _ _ _ reading (fixed value) fun values => by
        simp only [Hom.comp_apply]
        show (continuation (RePPL.Ch.Meaning.Memo.Translate.Typed.Called.readingAt (carried := urnCarried) point
          (Space.Comparison.ofAtomic tableEvidence (relabel _ values)), _)).val set = _
        rw [read_relabel shown]
        rfl
  | inr nothing =>
      cases nothing
      have split : storeInput store = (((entries store).length, seedsOf (entries store)), (storeInput store).2) :=
        Prod.ext (by rw [storeInput_apply]) rfl
      rw [split]
      refine Eq.trans (lintegral_heldTable_read (concentration_positive α) baseFinite base_isProbability _
        (entries store).length (seedsOf (entries store)) (storeInput store).2 (storeInput_hidden store read)
        reading) ?_
      refine Probability.Measure.lintegral_congr _ fun value => ?_
      have cons := storeInput_cons store point value
      show Probability.Measure.lintegral (urnHeld α (((entries store).length + 1,
        extendSeeds (entries store).length (seedsOf (entries store)) value),
          showAt (storeInput store).2 point value)) _ = _
      rw [← cons]
      have readLater : Keyed.cacheRead (entries (consStore point store value)) point = Sum.inl value := by
        unfold consStore entries
        rw [FirstOrder.List.decode_encode]
        show (if point = point then Sum.inl value else _) = _
        exact ite_eq_left rfl
      have shown : (storeInput (FirstOrder.List.encode (element := .product .nat (.real .all))
          ((point, value) :: entries store))).2 point = Sum.inr value := storeInput_held _ readLater
      refine Eq.trans (lintegral_heldTable_congr _ _ _ _ _ reading (fixed value) fun values => by
        show (continuation (RePPL.Ch.Meaning.Memo.Translate.Typed.Called.readingAt (carried := urnCarried) point
          (Space.Comparison.ofAtomic tableEvidence (relabel _ values)), _)).val set = _
        rw [read_relabel shown]
        rfl) ?_
      exact (bind_collapsed α (consStore point store value)
        (Hom.comp continuation (Space.pair (Hom.constant _ _ value) (Hom.identity _))) measurable).symm.trans
        (congrArg (fun law => law.val set) (related (Hom.constant _ _ value) value (consStore point store value)
          (fun other held earlier => (cacheRead_decide _ _ _ _).trans
            (cons_extends store read value other held ((cacheRead_decide _ _ _ _).trans earlier)))
          (constant value)))

theorem storeInput_empty :
    storeInput (FirstOrder.List.encode (element := .product .nat (.real .all)) []) =
      ((0, seedsOf []), fun _ => Sum.inl ()) := by
  have empty : entries (FirstOrder.List.encode (element := .product .nat (.real .all)) []) = [] := by
    unfold entries
    rw [FirstOrder.List.decode_encode]
  refine Prod.ext ?_ (funext fun key => storeInput_hidden _ (by rw [empty]; rfl))
  rw [storeInput_apply, empty]
  rfl

/-- At the empty store, the collapsed table is the urn's. -/
theorem collapsed_empty (α : Concentration) (memSafe : Safe (Code.memRec .nat .nat urnRank urnBody) Measure.Set.univ) :
    collapsed α (FirstOrder.List.encode (element := .product .nat (.real .all)) []) =
      Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Code.memRec .nat .nat urnRank urnBody) memSafe (α, ())) := by
  unfold collapsed
  rw [Hom.comp_apply]
  congr 1
  apply FirstOrder.Values.lawMeasure_injective .prob tableEvidence
  rw [collapsedLaw_lawMeasure, show FirstOrder.Values.lawMeasure .prob tableEvidence
      (Safe.Meaning.meaning (Code.memRec .nat .nat urnRank urnBody) memSafe (α, ())) = urnMeaning.kernel (α, ()) from
    (Safe.FirstOrder.FirstOrderInterpretation.kernel_apply urnMeaning (α, ())).symm,
    storeInput_empty, heldTable_empty]
  exact seededTable_empty (concentration_positive α) baseFinite base_isProbability _ (urn_layered α)
    (Safe.FirstOrder.FirstOrderInterpretation.kernel_isProbability urnMeaning _)
    (fun key table => Probability.Measure.Exchangeable.CopyUrn.seed_copies (source := Probability.Measure.Space.discrete Unit) natFloor_isFloor (concentration_positive α)
      baseFinite base_isProbability key table () (fun set measurable => body_seeded α key table set measurable)) _

theorem fetching_apply (input : (Space.Types.environment [.real .positive]).Carrier) (point : Nat)
    (store : (Space.Types.space StoreTy).Carrier) :
    RePPL.Ch.Meaning.Memo.Translate.Typed.Called.fetchingAt (carried := urnCarried)
        (.head : Var (Outer .nat (.real .all) :: [.real .positive]) (Outer .nat (.real .all)))
        (Safe.Meaning.meaning (Val.lam (.thunk fetchCode) : Val [.real .positive] (Outer .nat (.real .all)))
          (Safe.lam (Safe.thunk fetchCode_safe)) input, input) point store =
      Safe.Meaning.meaning fetchCode fetchCode_safe ((point, store), input) := by
  show Safe.Meaning.meaning (Val.lam (.thunk fetchCode) : Val [.real .positive] (Outer .nat (.real .all)))
      (Safe.lam (Safe.thunk fetchCode_safe)) input (point, store) = _
  rw [Safe.Values.lam_apply _ _ (Safe.thunk fetchCode_safe), Safe.Values.thunk_apply _ _ fetchCode_safe]

/-- The collapsed urn's fetch is supplied for the urn's table. -/
theorem urn_supplies : Supplies (base := [.real .positive]) .nat .nat urnRank urnBody fetchCode where
  safe := fetchCode_safe
  admitted := by
    refine ⟨fun input => collapsed input.2.1, fun _ => storeWorld, fun memSafe input => ?_,
      fun input store => collapsed_probability _ _, fun input => ?_⟩
    · obtain ⟨fetch, α, ⟨⟩⟩ := input
      exact collapsed_empty α memSafe
    · obtain ⟨α, ⟨⟩⟩ := input
      intro point store
      have target : Hom.comp (Space.Monad.Laws.embed .prob _)
          (RePPL.Ch.Meaning.Memo.Translate.Typed.Called.fetchingAt (carried := urnCarried)
            (.head : Var (Outer .nat (.real .all) :: [.real .positive]) (Outer .nat (.real .all)))
            (Safe.Meaning.meaning (Val.lam (.thunk fetchCode) : Val [.real .positive] (Outer .nat (.real .all)))
              (Safe.lam (Safe.thunk fetchCode_safe)) (α, ()), (α, ())) point) =
          Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp (Safe.Meaning.meaning fetchCode fetchCode_safe)
            (Space.pair (Space.pair (Hom.constant _ _ point) (Hom.identity _)) (Hom.constant _ _ (α, ())))) :=
        Hom.ext fun store => by
          rw [Hom.comp_apply, Hom.comp_apply, fetching_apply]
          rfl
      show Simulate.Square _ _ _ _ _ _ _
      rw [target]
      exact Simulate.Square.mono (fun value value' later related => (RePPL.Ch.Meaning.Memo.Translate.V.pure _ _ value value' later).mpr related)
        (collapsed_square α point store)

end Realize

/-- A bind's source, when it binds `first` at `grade`. -/
def bindSource {Γ : Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty} (first : Ch.Syntax.Type.Ty)
    (grade : Ch.Syntax.Type.Grade) (fallback : Code Γ grade first) : Code Γ g τ → Code Γ grade first
  | @Phrase.bind _ f _ l _ source _ =>
      if h : f = first ∧ l = grade then by obtain ⟨rfl, rfl⟩ := h; exact source else fallback
  | _ => fallback

abbrev urnCondition : Val SplitCtx (.sum .unit .unit) :=
  match urnSplit with
  | .sumCases (left := .unit) (right := .unit) scrutinee _ _ => scrutinee
  | _ => ch% α, draw, i, u, j ⊢ (inl () : Unit ⊕ Unit)

abbrev openedBody : Code UrnCtx .prob (.real .all) :=
  let uniformDraw := bindSource (.real .unitInterval) .prob (ch% promote fail) urnBody
  let pointer := bindSource .nat .prob (ch% promote fail) urnRest
  ch% do
    let u ← uniformDraw
    let index ← pointer
    match urnCondition with
    | inl _ => urnCopy
    | inr _ => gaussian (0, 1)

theorem gaussian_opened :
    gaussian.call (.cons freshArgument (.base Substitution.empty)) = urnFresh := rfl

theorem openedBody_eq : openedBody = urnBody := rfl

theorem urn_opened_supplies : Supplies (base := [.real .positive]) .nat .nat urnRank openedBody fetchCode :=
  openedBody_eq ▸ urn_supplies

attribute [scoped memo_fetch] urn_opened_supplies

end Examples.Studies.RecursiveMemo.Paper.Collapse.Urn
