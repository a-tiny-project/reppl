module

public import RePPL.Api
public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.Estimators.Collapsed
public import RePPL.Ch.Meaning.Space.Tensor.Mass
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Inference.SMC.Population.Filter
public import RePPL.Inference.SMC.Population.Rejuvenate
public import RePPL.Inference.Density.Law
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # IBIS at the law: the plate as a fold

The plate `collapse prior (vmap values body)` draws a shared parameter and
weighs it by the body's mass at every entry of `values`. The fold
`foldM prior (plateStep values body) (plateRows shape)` visits the shape's
indices one row at a time. Each row keeps the parameter and weighs it by the
body's mass at that row's entry. Both are the prior weighted by the product
of the lane masses in enumeration order, so they have one law
(`plate_chainAt`), at any argument, shared and result types.

The fold's step drops the body's result and keeps the parameter
(`plateStep_law`, from `Weighted.Law.keep_law`). The plate's mass is the
product of the body's masses at the entries (`vmap_apply` and
`Tensor.Laws.mass_product`).
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.IBIS

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax

section Code

variable {context : Ctx} {shape : Shape} {argument shared ty : Ty}

/-- Read the body's argument from the runtime lane, keeping the shared
parameter and outer environment. The lane is data, not a host index argument. -/
def laneRead (values : (context, shared) ⊢ argument^shape) :
    RePPL.Ch.Syntax.Binding.Substitution (argument :: shared :: context)
      (shared :: .index shape :: context)
  | _, .head =>
      ch% coordinate, sharedValue ⊢
          (values.rename (Renaming.lift (Renaming.weaken (.index shape))))[coordinate]
  | _, .tail .head => .var .head
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- The lane step keeps the shared parameter after running the body at the
lane the runtime row names. Its binder order is the ordinary step producer's. -/
@[trust_claim] def plateStep (values : (context, shared) ⊢ argument^shape)
    (body : Code (argument :: shared :: context) .sfin ty) :
    Code (shared :: .index shape :: context) .sfin shared :=
  ch% index, sharedValue ⊢ do
    let sampled ← body.subst (laneRead values)
    return sharedValue

/-- The shape's indices, in enumeration order, as a literal list. -/
def plateRows (shape : Shape) : Val context (.list (.index shape)) :=
  Ch.Meaning.FirstOrder.Fold.ofList
    ((Shape.enumerate shape).map fun lane => .literal (.index shape) lane)

end Code

section Law

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

variable {context : Ctx} {shape : Shape} {argument shared ty : Ty}
  {values : Val (shared :: context) (.tensor shape argument)}
  {body : Code (argument :: shared :: context) .sfin ty}

/-- The body's mass at a lane's entry, a shared value and an environment. -/
noncomputable def laneMassAt (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (lane : Shape.Index shape)
    (point : (space shared).Carrier) (input : (environment context).Carrier) : Real.ENNReal :=
  SFinite.mass (space ty)
    (meaning body bodySafe (meaning values valuesSafe (point, input) lane, point, input))

theorem laneRead_safe (valuesSafe : Safe values Measure.Set.univ) :
    ∀ {entry : Ty} (boundVar : Var (argument :: shared :: context) entry),
      Safe (laneRead values boundVar) Measure.Set.univ
  | _, .head => Safe.tensorIndex (Safe.rename _ _ valuesSafe) (Safe.var _)
  | _, .tail .head => Safe.var _
  | _, .tail (.tail _) => Safe.var _

theorem laneRead_agreement (valuesSafe : Safe values Measure.Set.univ)
    (point : (space shared).Carrier) (lane : Shape.Index shape)
    (input : (environment context).Carrier) :
    ∀ {entry : Ty} (boundVar : Var (argument :: shared :: context) entry),
      meaning (laneRead values boundVar) (laneRead_safe valuesSafe boundVar) (point, lane, input) =
        lookup boundVar (meaning values valuesSafe (point, input) lane, point, input)
  | _, .head => by
      refine (Ch.Meaning.Safe.Rules.tensorIndex_apply _ _ _ (Safe.rename _ _ valuesSafe) (Safe.var _)
        _).trans ?_
      rw [Ch.Meaning.Safe.Values.var_apply]
      exact congrArg (fun table => Hom.apply table lane)
        (rename_at values valuesSafe (Renaming.lift (Renaming.weaken (.index shape)))
          (Safe.rename _ _ valuesSafe)
          ((point, lane, input) : (environment (shared :: .index shape :: context)).Carrier)
          ((point, input) : (environment (shared :: context)).Carrier)
          fun boundVar => by cases boundVar <;> rfl)
  | _, .tail .head => Ch.Meaning.Safe.Values.var_apply _ _ _
  | _, .tail (.tail _) => Ch.Meaning.Safe.Values.var_apply _ _ _

theorem plateRows_each (shape : Shape) : ∀ row ∈ (Shape.enumerate shape).map
      (fun lane => (.literal (.index shape) lane : Val context (.index shape))),
      Safe row Measure.Set.univ := by
  intro row member
  obtain ⟨lane, _, rfl⟩ := List.mem_map.mp member
  exact Safe.literal _ _

theorem plateRows_safe (shape : Shape) :
    Safe (plateRows (context := context) shape) Measure.Set.univ :=
  Ch.Meaning.Fold.Laws.Fold.ofList_safe (plateRows_each shape)

/-- The rows decode to the shape's enumeration at every environment. -/
theorem plateRows_decode (shape : Shape) (rowsSafe : Safe (plateRows (context := context) shape)
    Measure.Set.univ) (input : (environment context).Carrier) :
    Ch.Meaning.FirstOrder.List.decode (meaning (plateRows shape) rowsSafe input) =
      Shape.enumerate shape := by
  unfold plateRows
  rw [Ch.Meaning.Fold.Laws.Fold.ofList_map_apply
      (fun lane => (.literal (.index shape) lane : Val context (.index shape))) input _
      (plateRows_each shape),
    Ch.Meaning.FirstOrder.List.decode_encode]
  refine (List.map_congr_left fun lane _ => ?_).trans (List.attach_map_subtype_val _)
  exact Ch.Meaning.Safe.Rules.literal_apply _ _ _ _

theorem plateStep_safe (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) : Safe (plateStep values body) Measure.Set.univ :=
  Safe.bind (Safe.subst _ _ (laneRead_safe valuesSafe) bodySafe) (Safe.ret (Safe.var _))

/-- A row keeps the shared value, weighed by the body's mass at the row's
entry. -/
@[trust_claim] theorem plateStep_law (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (stepSafe : Safe (plateStep values body) Measure.Set.univ)
    (point : (space shared).Carrier) (lane : Shape.Index shape)
    (input : (environment context).Carrier) :
    meaning (plateStep values body) stepSafe (point, lane, input) =
      SFinite.scale (space shared)
        (laneMassAt valuesSafe bodySafe lane point input, SFinite.pure (space shared) point) := by
  have substituted := Safe.subst _ _ (laneRead_safe valuesSafe) bodySafe
  have kept := Weighted.Law.keep_law (value := (Val.var Var.head :
      Val (shared :: .index shape :: context) shared)) substituted (Safe.var _) stepSafe
    (point, lane, input)
  refine kept.trans ?_
  rw [Ch.Meaning.Safe.Values.var_apply]
  congr 2
  exact congrArg (SFinite.mass (space ty))
    (subst_at body bodySafe (laneRead values) (laneRead_safe valuesSafe) substituted
      (point, lane, input) _ (laneRead_agreement valuesSafe point lane input))

/-- The rows from a shared value keep it, weighed by the product of the lane
masses in the rows' order. -/
@[trust_claim] theorem plateRest (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (stepSafe : Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap) Measure.Set.univ)
    (input : (environment context).Carrier) :
    (lanes : List (Shape.Index shape)) → (point : (space shared).Carrier) →
      Ch.Meaning.Fold.Rule.Fold.rest ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
          stepSafe input lanes point =
        SFinite.scale (space shared)
          (lanes.foldr (fun lane total => Real.ENNReal.mul (laneMassAt valuesSafe bodySafe lane point input) total)
            Real.ENNReal.one, SFinite.pure (space shared) point)
  | [], point => (SFinite.scale_one _).symm
  | lane :: lanes, point => by
      rw [Ch.Meaning.Fold.Laws.Fold.rest_cons_sfin]
      have swapped : meaning ((plateStep values body).rename Ch.Meaning.Space.Laws.swap) stepSafe
          (lane, point, input) =
          meaning (plateStep values body) (plateStep_safe valuesSafe bodySafe) (point, lane, input) :=
        rename_at _ (plateStep_safe valuesSafe bodySafe) _ stepSafe _ _
          (Ch.Meaning.Space.Laws.swap_agreement (first := .index shape) (second := shared) lane point input)
      rw [swapped, plateStep_law valuesSafe bodySafe, ← SFinite.scale_bind, SFinite.pure_bind,
        plateRest valuesSafe bodySafe stepSafe input lanes point, SFinite.scale_scale]
      rfl

/-- Semantic equivalence theorem identifying a collapsed plate
(`Code.collapse prior (.vmap values body)`) with an explicit sequential
`Code.foldM` of `plateStep values body` over all indices of `shape`: both
denote `prior` reweighted by the product of `body`'s total masses across lanes.

Requires global `Safe` witnesses for `prior`, `values`, `body`, the folded
program, and the collapsed `vmap`, holding pointwise at every environment
`input`.

Semantic foundation behind `plateAt` and `ibis`. Surface scripts invoke
`apply_rule ibis` rather than rewriting by `plate_chainAt` directly. -/
@[api rules, trust_claim] theorem plate_chainAt {prior : Code context .sfin shared}
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (foldSafe : Safe (Code.foldM prior ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
      (plateRows shape)) Measure.Set.univ)
    (plateSafe : Safe (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body))
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Code.foldM prior ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
        (plateRows shape)) foldSafe input =
      meaning (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body)) plateSafe input := by
  have stepSafe : Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ (plateStep_safe valuesSafe bodySafe)
  have each := plateRows_each (context := context) shape
  have rowsSafe := plateRows_safe (context := context) shape
  have vmapSafe : Safe (Code.vmap values body) Measure.Set.univ := Safe.vmap valuesSafe (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
  have keptSafe : Safe (Code.bind (Code.vmap values body)
      (.ret (Val.var Var.head.tail : Val (.tensor shape ty :: shared :: context) shared)))
      Measure.Set.univ := Safe.bind vmapSafe (Safe.ret (Safe.var _))
  have rows := plateRows_decode shape rowsSafe input
  rw [Ch.Meaning.Fold.Laws.foldM_sfin_apply prior _ _ foldSafe priorSafe stepSafe rowsSafe input,
    rows]
  change _ = meaning (Code.bind prior (Code.bind (Code.vmap values body)
    (.ret (Val.var Var.head.tail : Val (.tensor shape ty :: shared :: context) shared)))) plateSafe input
  rw [Ch.Meaning.Fold.Laws.bind_sfin_everywhere prior _ plateSafe priorSafe keptSafe input]
  refine SFinite.bind_congr rfl fun point => ?_
  rw [plateRest valuesSafe bodySafe stepSafe input]
  refine Eq.trans ?_ (Weighted.Law.keep_law (value := (Val.var Var.head :
    Val (shared :: context) shared)) vmapSafe (Safe.var _) keptSafe (point, input)).symm
  rw [Ch.Meaning.Safe.Values.var_apply]
  congr 2
  change _ = SFinite.mass _ (meaning (Code.vmap values body) vmapSafe (point, input))
  rw [Ch.Meaning.Safe.Values.vmap_apply values body vmapSafe valuesSafe bodySafe]
  change _ = SFinite.mass _ (SFinite.map _ _)
  rw [SFinite.mass_map, Ch.Meaning.Space.Tensor.Laws.mass_product]
  rfl

end Law

section Prefix

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

variable {context : Ctx}

/-- A list cut after its first occurrence of a value. -/
def cutAfter {shape : Shape} (current : Shape.Index shape) (lanes : List (Shape.Index shape)) :
    List (Shape.Index shape) :=
  lanes.foldr (fun lane rest => lane :: cond (Shape.indexEqual shape lane current) [] rest) []

/-- Cut after a value that first occurs after `visited`, a list keeps `visited`
and the value. -/
theorem cutAfter_reached {shape : Shape} (current : Shape.Index shape) :
    (visited : List (Shape.Index shape)) → (remaining : List (Shape.Index shape)) →
      current ∉ visited → cutAfter current (visited ++ current :: remaining) = visited ++ [current]
  | [], remaining, _ => by
      simp only [cutAfter, List.nil_append, List.foldr_cons,
        Shape.indexEqual_iff.mpr rfl, Bool.cond_true]
  | lane :: visited, remaining, fresh => by
      have other : Shape.indexEqual shape lane current = false := by
        cases equal : Shape.indexEqual shape lane current
        · rfl
        · exact absurd (List.mem_cons.mpr (.inl (Shape.indexEqual_iff.mp equal).symm)) fresh
      have rest := cutAfter_reached current visited remaining
        fun member => fresh (List.mem_cons_of_mem _ member)
      simp only [cutAfter] at rest ⊢
      rw [List.cons_append, List.foldr_cons, other, Bool.cond_false, rest, List.cons_append]

/-- A step that ignores an extra variable beneath its row and state folds as
the step does. -/
theorem rest_weaken {row state extra : Ty} (step : Code (row :: state :: context) .sfin state)
    (stepSafe : Safe step Measure.Set.univ)
    (weakSafe : Safe (step.rename (Renaming.lift (Renaming.lift (Renaming.weaken extra))))
      Measure.Set.univ)
    (current : (space extra).Carrier) (input : (environment context).Carrier) :
    (lanes : List (space row).Carrier) → (point : (space state).Carrier) →
      Ch.Meaning.Fold.Rule.Fold.rest (step.rename (Renaming.lift (Renaming.lift (Renaming.weaken extra))))
          weakSafe ((current, input) : (environment (extra :: context)).Carrier) lanes point =
        Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input lanes point
  | [], _ => rfl
  | lane :: lanes, point => by
      rw [Ch.Meaning.Fold.Laws.Fold.rest_cons_sfin, Ch.Meaning.Fold.Laws.Fold.rest_cons_sfin,
        rename_at step stepSafe _ weakSafe
          ((lane, point, current, input) : (environment (row :: state :: extra :: context)).Carrier)
          ((lane, point, input) : (environment (row :: state :: context)).Carrier)
          fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail boundVar =>
                cases boundVar with
                | head => rfl
                | tail _ => rfl]
      exact SFinite.bind_congr rfl fun next => rest_weaken step stepSafe weakSafe current input lanes next

/-- The rows up to and including the current lane, in enumeration order: each
lane is kept, and the list is cut after the current one. -/
def platePrefixRowsAt (shape : Shape) : Val (.index shape :: context) (.list (.index shape)) :=
  let lanes := (plateRows (context := context) shape).weaken (.index shape)
  ch% current ⊢
    foldr (fun lane rest => lane :: (if lane == current then [] else rest)) [] lanes

theorem platePrefixRowsAt_safe (shape : Shape) :
    Safe (platePrefixRowsAt (context := context) shape) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons (Safe.var _)
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil (Safe.var _)))))
    Safe.listNil (Safe.rename _ _ (plateRows_safe shape))

theorem cut_encoded {shape : Shape} (current : Shape.Index shape) :
    (lanes : List (Shape.Index shape)) →
      Ch.Meaning.FirstOrder.List.decode (element := .index shape) (lanes.foldr
          (fun lane rest => Ch.Meaning.FirstOrder.List.encode (element := .index shape) (lane ::
            Ch.Meaning.FirstOrder.List.decode (element := .index shape)
              (cond (Shape.indexEqual shape lane current)
                (Ch.Meaning.FirstOrder.List.encode (element := .index shape) []) rest)))
          (Ch.Meaning.FirstOrder.List.encode (element := .index shape) [])) =
        cutAfter current lanes
  | [] => Ch.Meaning.FirstOrder.List.decode_encode _
  | lane :: lanes => by
      rw [List.foldr_cons, Ch.Meaning.FirstOrder.List.decode_encode]
      simp only [cutAfter, List.foldr_cons]
      congr 1
      cases Shape.indexEqual shape lane current
      · exact cut_encoded current lanes
      · exact Ch.Meaning.FirstOrder.List.decode_encode _

/-- The prefix rows at a lane decode to the enumeration cut after that lane. -/
theorem platePrefixRowsAt_decode (shape : Shape)
    (safe : Safe (platePrefixRowsAt (context := context) shape) Measure.Set.univ)
    (current : Shape.Index shape) (input : (environment context).Carrier) :
    Ch.Meaning.FirstOrder.List.decode
        (meaning (platePrefixRowsAt shape) safe ((current, input) :
          (environment (.index shape :: context)).Carrier)) =
      cutAfter current (Shape.enumerate shape) := by
  have rowsSafe := plateRows_safe (context := context) shape
  have weakSafe : Safe ((plateRows (context := context) shape).weaken (.index shape))
      Measure.Set.univ := Safe.rename _ _ rowsSafe
  have stepSafe : Safe (Phrase.lam (Phrase.lam (Phrase.listCons (Phrase.var (Var.tail Var.head))
      (Phrase.ite (Phrase.indexEq (Phrase.var (Var.tail Var.head))
        (Phrase.var (Var.tail (Var.tail Var.head)))) Phrase.listNil (Phrase.var Var.head)))) :
      Val (.index shape :: context) (.arrow (.index shape)
        (.arrow (.list (.index shape)) (.list (.index shape))))) Measure.Set.univ :=
    Safe.lam (Safe.lam (Safe.listCons (Safe.var _)
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil (Safe.var _))))
  refine (congrArg Ch.Meaning.FirstOrder.List.decode
    (Ch.Meaning.Safe.Values.listFold_apply _ _ _ safe stepSafe Safe.listNil weakSafe
      ((current, input) : (environment (.index shape :: context)).Carrier))).trans ?_
  have weakened : meaning ((plateRows (context := context) shape).weaken (.index shape)) weakSafe
      ((current, input) : (environment (.index shape :: context)).Carrier) =
      meaning (plateRows shape) rowsSafe input :=
    rename_at _ rowsSafe _ weakSafe _ input (fun _ => rfl)
  rw [weakened, plateRows_decode shape rowsSafe input, Ch.Meaning.Safe.Rules.listNil_apply]
  refine Eq.trans ?_ (cut_encoded current (Shape.enumerate shape))
  congr 1
  apply congrArg (fun step => List.foldr step _ _)
  funext lane rest
  rw [Ch.Meaning.Safe.Values.lam_apply _ stepSafe (Safe.lam (Safe.listCons (Safe.var _)
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil (Safe.var _)))),
    Ch.Meaning.Safe.Values.lam_apply _ _ (Safe.listCons (Safe.var _)
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil (Safe.var _))),
    Ch.Meaning.Safe.Rules.listCons_apply _ _ _ (Safe.var _)
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil (Safe.var _)),
    Ch.Meaning.Safe.Values.ite_apply _ _ _ _ (Safe.indexEq (Safe.var _) (Safe.var _)) Safe.listNil
      (Safe.var _),
    Ch.Meaning.Safe.Rules.indexEq_apply _ _ _ (Safe.var _) (Safe.var _),
    Ch.Meaning.Safe.Rules.listNil_apply]
  simp only [Ch.Meaning.Safe.Values.var_apply]
  rfl

end Prefix

section PrefixWeight

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

variable {context : Ctx} {shape : Shape} {shared : Ty}

theorem plateRows_pure_of (lanes : List (Shape.Index shape)) :
    Pure (Ch.Meaning.FirstOrder.Fold.ofList
      (lanes.map fun lane => (.literal (.index shape) lane : Val context (.index shape)))) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes rest =>
      rw [List.map_cons]
      unfold Ch.Meaning.FirstOrder.Fold.ofList
      exact Ch.Surface.Derived.List.consValue_pure rfl rest

theorem plateRows_pure (shape : Shape) : Pure (plateRows (context := context) shape) :=
  plateRows_pure_of _

theorem platePrefixRowsAt_pure (shape : Shape) :
    Pure (platePrefixRowsAt (context := context) shape) := by
  change (Phrase.listFold _ _ ((plateRows (context := context) shape).weaken (.index shape))).admitted
    = true
  simp [Phrase.admitted, phrase_walk, Phrase.weaken, Phrase.admitted_rename, plateRows_pure shape]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A scalar over (shared, lane, environment) read with the lane as a fold
row beneath the shared value and the current lane. -/
def laneAt (laneMass : Val (shared :: .index shape :: context) (.real .nonneg)) :
    Val (.index shape :: shared :: .index shape :: context) (.real .nonneg) :=
  (laneMass.rename (Renaming.lift (Renaming.lift (Renaming.weaken (.index shape))))).rename
    Ch.Meaning.Space.Laws.swap

/-- The product of a lane scalar over the rows up to and including the current
lane. -/
def prefixWeight (laneMass : Val (shared :: .index shape :: context) (.real .nonneg)) :
    Val (shared :: .index shape :: context) (.real .nonneg) :=
  let mass := laneAt laneMass
  let rows := (platePrefixRowsAt (context := context) shape).weaken shared
  ch% foldr (fun lane product => mass * product) 1 rows

theorem prefixWeight_pure {laneMass : Val (shared :: .index shape :: context) (.real .nonneg)}
    (lanePure : Pure laneMass) : Pure (prefixWeight laneMass) := by
  change (Phrase.listFold _ _ ((platePrefixRowsAt (context := context) shape).weaken shared)).admitted
    = true
  have atPure : (laneAt laneMass).admitted = true := by
    unfold laneAt
    rw [Phrase.admitted_rename, Phrase.admitted_rename]
    exact lanePure
  simp [Phrase.admitted, phrase_walk, Phrase.weaken, Phrase.admitted_rename,
    platePrefixRowsAt_pure shape, atPure]
  and_intros <;> rfl

theorem prefixWeight_safe {laneMass : Val (shared :: .index shape :: context) (.real .nonneg)}
    (laneSafe : Safe laneMass Measure.Set.univ) : Safe (prefixWeight laneMass) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.binary _
    (Safe.rename _ _ (Safe.rename _ _ (Safe.rename _ _ laneSafe))) (Safe.var _))))
    (Safe.literal _ _) (Safe.rename _ _ (platePrefixRowsAt_safe shape))

theorem finite_foldr_mul {ι : Type} (factor : ι → Real.NNReal) :
    (lanes : List ι) →
      Real.ENNReal.finite (lanes.foldr (fun lane total => Real.NNReal.mul (factor lane) total)
          (Ch.Meaning.Space.Values.literalPoint (place := .top) (.real .nonneg) ⟨1, by decide⟩)) =
        lanes.foldr (fun lane total => Real.ENNReal.mul (Real.ENNReal.finite (factor lane)) total)
          Real.ENNReal.one
  | [] => congrArg Real.ENNReal.finite Real.NNReal.ofRat_one
  | lane :: lanes => by
      rw [List.foldr_cons, List.foldr_cons, ← finite_foldr_mul factor lanes,
        Real.ENNReal.finite_mul_finite]

/-- The prefix weight at a lane is the product of the lane scalar over the
enumeration cut after that lane. -/
theorem prefixWeight_apply {laneMass : Val (shared :: .index shape :: context) (.real .nonneg)}
    (laneSafe : Safe laneMass Measure.Set.univ) (safe : Safe (prefixWeight laneMass) Measure.Set.univ)
    (point : (space shared).Carrier) (current : Shape.Index shape)
    (input : (environment context).Carrier) :
    Real.ENNReal.finite (meaning (prefixWeight laneMass) safe
        ((point, current, input) : (environment (shared :: .index shape :: context)).Carrier)) =
      (cutAfter current (Shape.enumerate shape)).foldr
        (fun lane total => Real.ENNReal.mul
          (Real.ENNReal.finite (meaning laneMass laneSafe
            ((point, lane, input) : (environment (shared :: .index shape :: context)).Carrier)))
          total)
        Real.ENNReal.one := by
  have rowsSafe : Safe ((platePrefixRowsAt (context := context) shape).weaken shared)
      Measure.Set.univ := Safe.rename _ _ (platePrefixRowsAt_safe shape)
  have liftedSafe : Safe (laneMass.rename (Renaming.lift (Renaming.lift
      (Renaming.weaken (.index shape))))) Measure.Set.univ := Safe.rename _ _ laneSafe
  have atSafe : Safe (laneAt laneMass) Measure.Set.univ := Safe.rename _ _ liftedSafe
  have weakSafe : Safe ((laneAt laneMass).weaken (.real .nonneg)) Measure.Set.univ :=
    Safe.rename _ _ atSafe
  have bodySafe : Safe (Phrase.binary (.mul rfl) ((laneAt laneMass).weaken (.real .nonneg))
      (Phrase.var Var.head) : Val (.real .nonneg :: .index shape :: shared :: .index shape :: context)
        (.real .nonneg)) Measure.Set.univ :=
    Safe.binary _ weakSafe (Safe.var _)
  have stepSafe : Safe (Phrase.lam (Phrase.lam (Phrase.binary (.mul rfl)
      ((laneAt laneMass).weaken (.real .nonneg)) (Phrase.var Var.head))) :
      Val (shared :: .index shape :: context)
        (.arrow (.index shape) (.arrow (.real .nonneg) (.real .nonneg)))) Measure.Set.univ :=
    Safe.lam (Safe.lam bodySafe)
  have stepAt : ∀ lane rest, meaning _ stepSafe
      ((point, current, input) : (environment (shared :: .index shape :: context)).Carrier) lane rest =
      Real.NNReal.mul (meaning laneMass laneSafe
        ((point, lane, input) : (environment (shared :: .index shape :: context)).Carrier)) rest := by
    intro lane rest
    rw [Ch.Meaning.Safe.Values.lam_apply _ stepSafe (Safe.lam bodySafe),
      Ch.Meaning.Safe.Values.lam_apply _ _ bodySafe,
      Ch.Meaning.Safe.Values.binary_apply _ _ _ _ weakSafe (Safe.var _),
      Ch.Meaning.Safe.Values.var_apply]
    have weakened : meaning ((laneAt laneMass).weaken (.real .nonneg)) weakSafe
        ((rest, lane, point, current, input) :
          (environment (.real .nonneg :: .index shape :: shared :: .index shape :: context)).Carrier) =
        meaning (laneAt laneMass) atSafe
          ((lane, point, current, input) :
            (environment (.index shape :: shared :: .index shape :: context)).Carrier) :=
      rename_at _ atSafe _ weakSafe _ _ (fun _ => rfl)
    have swapped : meaning (laneAt laneMass) atSafe
          ((lane, point, current, input) :
            (environment (.index shape :: shared :: .index shape :: context)).Carrier) =
        meaning _ liftedSafe
          ((point, lane, current, input) :
            (environment (shared :: .index shape :: .index shape :: context)).Carrier) :=
      rename_at _ liftedSafe _ atSafe _ _
        (@Ch.Meaning.Space.Laws.swap_agreement (.index shape :: context) (.index shape) shared lane
          point (current, input))
    have lifted : meaning _ liftedSafe
          ((point, lane, current, input) :
            (environment (shared :: .index shape :: .index shape :: context)).Carrier) =
        meaning laneMass laneSafe
          ((point, lane, input) : (environment (shared :: .index shape :: context)).Carrier) :=
      rename_at laneMass laneSafe _ liftedSafe _ _ fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail _ => rfl
    rw [weakened, swapped, lifted]
    rfl
  have weakened : meaning ((platePrefixRowsAt (context := context) shape).weaken shared) rowsSafe
      ((point, current, input) : (environment (shared :: .index shape :: context)).Carrier) =
      meaning (platePrefixRowsAt shape) (platePrefixRowsAt_safe shape)
        ((current, input) : (environment (.index shape :: context)).Carrier) :=
    rename_at _ (platePrefixRowsAt_safe shape) _ rowsSafe _ _ (fun _ => rfl)
  refine (congrArg Real.ENNReal.finite
    (Ch.Meaning.Safe.Values.listFold_apply _ _ _ safe stepSafe (Safe.literal _ _) rowsSafe
      ((point, current, input) : (environment (shared :: .index shape :: context)).Carrier))).trans ?_
  rw [weakened, platePrefixRowsAt_decode]
  simp only [stepAt, Ch.Meaning.Safe.Rules.literal_apply]
  exact finite_foldr_mul _ _

end PrefixWeight

section Rules

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Exact.Law.Continuous.Law (IntegralAnswer)

variable {context : Ctx} {shape : Shape} {argument shared ty : Ty} {X : Core.Law.QSpace}
  {values : Val (shared :: context) (.tensor shape argument)}
  {body : Code (argument :: shared :: context) .sfin ty}

theorem laneRead_admits (valuesPure : Pure values) :
    Ch.Syntax.Binding.Substitution.Admits (laneRead values)
  | _, .head, _ => by
      change (values.rename (Renaming.lift (Renaming.weaken (.index shape)))).admitted && true = true
      rw [Phrase.admitted_rename, valuesPure]
      rfl
  | _, .tail .head, total => total
  | _, .tail (.tail _), total => total

/-- The body's environment at a lane: the lane's entry of `values`, the shared
value and the outer environment. -/
noncomputable def laneEncoding (valuesSafe : Safe values Measure.Set.univ) :
    Hom (environment (shared :: .index shape :: context))
      (environment (argument :: shared :: context)) :=
  Space.pair (meaning (laneRead values Var.head) (laneRead_safe valuesSafe Var.head))
    (Space.pair (Space.first _ _) (Hom.comp (Space.second _ _) (Space.second _ _)))

/-- Single-lane weighted-step rule for IBIS plates: builds a properly weighted
sampler (`weightedSamplerAt`) for one plate step, keeping the shared parameter
unchanged and multiplying its weight by `body`'s exact total mass at the lane's
entry of `values`.

Requires `Safe values`, `Pure values`, and a law-level `Mass` (`IntegralAnswer`
of `1`) for `body` at every lane's environment `laneEncoding valuesSafe`.

Building block used by `ibisAt` and custom plate filters. Surface users
typically invoke `apply_rule ibis`. -/
@[api rules, macro_inline, trust_claim] def laneStepAt {encode : Hom X (environment context)}
    (valuesSafe : Safe values Measure.Set.univ) (valuesPure : Pure values)
    (mass : IntegralAnswer
      (Hom.comp (laneEncoding valuesSafe)
        (Weighted.Law.extendEncoding shared
          (Weighted.Law.extendEncoding (.index shape) encode)))
      body fun _ => Real.ENNReal.one) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (Weighted.Law.extendEncoding (.index shape)
          (Weighted.Law.extendEncoding shared encode)) shared)
      ((plateStep values body).rename Ch.Meaning.Space.Laws.swap) :=
  Weighted.Law.swapAt
    (Weighted.Law.keepAt
      (value := (Val.var Var.head : Val (shared :: .index shape :: context) shared)) (Safe.var _)
      (mass.subst (laneRead values) (laneRead_admits valuesPure) (laneRead_safe valuesSafe) id
        fun _ {_} boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => exact Ch.Meaning.Safe.Values.var_apply _ _ _
              | tail boundVar => exact Ch.Meaning.Safe.Values.var_apply _ _ _))

/-- Generic plate-transport rule: transports any law-based inference `Answer`
for the sequential fold `Code.foldM prior (plateStep values body) (plateRows shape)`
back to the collapsed plate `Code.collapse prior (.vmap values body)` without
changing the delivered exhibit, via `plate_chainAt`.

Requires global safety of `prior`, `values`, and `body`, plus a `LawAnswer`
for the folded plate program.

Law-level transport underlying `ibisAt` and custom refreshed plate filters.
Surface users normally apply `apply_rule ibis`. -/
@[api rules, macro_inline, trust_claim] def plateAt
    {request : Core.Request (Core.Law.LawFamily (environment context) (space shared))}
    {prior : Code context .sfin shared}
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (answer : Core.Law.LawAnswer request
      (Code.foldM prior ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
        (plateRows shape))) :
    Core.Law.LawAnswer request (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body)) :=
  answer.ofDenotation fun _ denotes => by
    obtain ⟨foldSafe, same⟩ := denotes
    have plateSafe : Safe (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body))
        Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind
        (Safe.vmap valuesSafe (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe))
        (Safe.ret (Safe.var _)))
    exact ⟨plateSafe, same.trans (congrArg (Hom.comp _) (Hom.ext fun input =>
      plate_chainAt priorSafe valuesSafe bodySafe foldSafe plateSafe input))⟩

/-- The prefix model: the lane step folded over the rows up to and including
the current lane. After a lane, an IBIS population targets it. -/
def platePrefix (prior : Code context .sfin shared)
    (values : Val (shared :: context) (.tensor shape argument))
    (body : Code (argument :: shared :: context) .sfin ty) :
    Code (.index shape :: context) .sfin shared :=
  Code.foldM (prior.weaken (.index shape))
    (((plateStep values body).rename Ch.Meaning.Space.Laws.swap).rename
      (Renaming.lift (Renaming.lift (Renaming.weaken (.index shape)))))
    (platePrefixRowsAt shape)

theorem platePrefix_safe {prior : Code context .sfin shared}
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    Safe (platePrefix prior values body) Measure.Set.univ :=
  Ch.Meaning.Fold.Rule.Fold.foldM_safe (Safe.rename _ _ priorSafe)
    (Safe.rename _ _ (Safe.rename _ _ (plateStep_safe valuesSafe bodySafe)))
    (platePrefixRowsAt_safe shape)

/-- At a lane, the prefix model has the law the fold reaches after the rows
up to and including that lane. -/
@[trust_claim] theorem platePrefix_law {prior : Code context .sfin shared}
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (prefixSafe : Safe (platePrefix prior values body) Measure.Set.univ)
    (current : Shape.Index shape) (input : (environment context).Carrier) :
    meaning (platePrefix prior values body) prefixSafe
        ((current, input) : (environment (.index shape :: context)).Carrier) =
      SMC.Population.Fold.reached priorSafe
        (Safe.rename _ _ (plateStep_safe valuesSafe bodySafe) :
          Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap) Measure.Set.univ)
        input (cutAfter current (Shape.enumerate shape)) := by
  have stepSafe : Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ (plateStep_safe valuesSafe bodySafe)
  have weakStep := Safe.rename _ (Renaming.lift (Renaming.lift (Renaming.weaken (.index shape))))
    stepSafe
  have weakPrior : Safe (prior.weaken (.index shape)) Measure.Set.univ := Safe.rename _ _ priorSafe
  refine (Ch.Meaning.Fold.Laws.foldM_sfin_apply _ _ _ prefixSafe weakPrior weakStep
      (platePrefixRowsAt_safe shape)
      ((current, input) : (environment (.index shape :: context)).Carrier)).trans ?_
  rw [platePrefixRowsAt_decode]
  have priorAt : meaning (prior.weaken (.index shape)) weakPrior
      ((current, input) : (environment (.index shape :: context)).Carrier) =
      meaning prior priorSafe input := rename_at _ priorSafe _ weakPrior _ _ (fun _ => rfl)
  rw [priorAt]
  exact SFinite.bind_congr rfl fun point => rest_weaken _ stepSafe weakStep current input _ point

/-- The body's mass at a lane, read as a scalar over the shared value, the lane
and the environment. -/
def laneScalar (valuesPure : Pure values)
    (mass : Exact.Law.Continuous.Law.Scalar (argument :: shared :: context)) :
    Exact.Law.Continuous.Law.Scalar (shared :: .index shape :: context) :=
  ⟨mass.value.subst (laneRead values),
    Phrase.admitted_subst _ (laneRead_admits valuesPure) mass.executable⟩

theorem laneScalar_apply (valuesSafe : Safe values Measure.Set.univ) (valuesPure : Pure values)
    (mass : Exact.Law.Continuous.Law.Scalar (argument :: shared :: context))
    (point : (space shared).Carrier) (lane : Shape.Index shape)
    (input : (environment context).Carrier) :
    (laneScalar valuesPure mass).eval ((point, lane, input) :
        (environment (shared :: .index shape :: context)).Carrier) =
      mass.eval (laneEncoding valuesSafe ((point, lane, input) :
        (environment (shared :: .index shape :: context)).Carrier)) :=
  subst_at mass.value mass.safe (laneRead values) (laneRead_safe valuesSafe) _ _ _
    fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => exact Ch.Meaning.Safe.Values.var_apply _ _ _
          | tail boundVar => exact Ch.Meaning.Safe.Values.var_apply _ _ _

/-- The prefix model's density: the prior's density at the shared value, times
the body's mass at every lane up to and including the current one. -/
def prefixDensityScalar (valuesPure : Pure values)
    (density : Exact.Law.Continuous.Law.Scalar (shared :: context))
    (mass : Exact.Law.Continuous.Law.Scalar (argument :: shared :: context)) :
    Exact.Law.Continuous.Law.Scalar (shared :: .index shape :: context) :=
  let prior := density.value.rename (Renaming.lift (Renaming.weaken (.index shape)))
  let lanes := prefixWeight (laneScalar valuesPure mass).value
  ⟨ch% prior * lanes, by
    have weightPure := prefixWeight_pure (laneScalar valuesPure mass).executable
    have densityPure : (density.value.rename
        (Renaming.lift (Renaming.weaken (.index shape)))).admitted = true := by
      rw [Phrase.admitted_rename]
      exact density.executable
    change (density.value.rename (Renaming.lift (Renaming.weaken (.index shape)))).admitted &&
      (prefixWeight (laneScalar valuesPure mass).value).admitted = true
    rw [densityPure, weightPure]
    rfl⟩

/-- The prefix model has a density against the prior's reference: the prior's
density times the lane masses up to and including the current lane. -/
@[macro_inline, trust_claim] def platePrefixDensityAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space shared)} {prior : Code context .sfin shared}
    (valuesSafe : Safe values Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (valuesPure : Pure values)
    (priorDensity : Core.Law.LawAnswer
      (Density.Law.densityAt encode shared reference) prior)
    (mass : IntegralAnswer
      (Hom.comp (laneEncoding valuesSafe)
        (Weighted.Law.extendEncoding shared
          (Weighted.Law.extendEncoding (.index shape) encode)))
      body fun _ => Real.ENNReal.one) :
    Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding (.index shape) encode)
        shared fun point => reference point.2)
      (platePrefix prior values body) where
  exhibit := prefixDensityScalar valuesPure priorDensity.exhibit mass.exhibit
  holds := by
    obtain ⟨priorSafe, priorReading⟩ := priorDensity.denotation
    have prefixSafe := platePrefix_safe priorSafe valuesSafe bodySafe
    have stepSafe : Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
        Measure.Set.univ := Safe.rename _ _ (plateStep_safe valuesSafe bodySafe)
    let scalar := prefixDensityScalar valuesPure priorDensity.exhibit mass.exhibit
    refine ⟨_, Hom.comp (Density.Law.scalarWeight scalar)
        (Space.productMap (Hom.identity _)
          (Weighted.Law.extendEncoding (.index shape) encode)),
      Core.Law.lawDenotation _ prefixSafe, fun y => ?_, fun _ _ => rfl⟩
    obtain ⟨lane, x⟩ := y
    have laneSafe := (laneScalar valuesPure mass.exhibit).safe
    have weightSafe := prefixWeight_safe laneSafe
    let gain : Hom (space shared) SFinite.weightSpace :=
      Hom.comp SFinite.finiteWeight
        (Hom.comp (meaning (prefixWeight (laneScalar valuesPure mass.exhibit).value) weightSafe)
          (Space.pair (Hom.identity (space shared))
            (Hom.constant (space shared) (environment (.index shape :: context))
              ((lane, encode x) : (environment (.index shape :: context)).Carrier))))
    have laneMass : ∀ (point : (space shared).Carrier) (other : Shape.Index shape),
        Real.ENNReal.finite (meaning (laneScalar valuesPure mass.exhibit).value laneSafe
          ((point, other, encode x) : (environment (shared :: .index shape :: context)).Carrier)) =
          laneMassAt valuesSafe bodySafe other point (encode x) := by
      intro point other
      refine (congrArg Real.ENNReal.finite
        (laneScalar_apply valuesSafe valuesPure mass.exhibit point other (encode x))).trans ?_
      refine (mass.mass bodySafe (point, other, x)).trans ?_
      unfold laneMassAt
      exact congrArg (fun entry => SFinite.mass (space ty) (meaning body bodySafe
          ((entry, point, encode x) : (environment (argument :: shared :: context)).Carrier)))
        (laneRead_agreement valuesSafe point other (encode x) Var.head)
    have gainAt : ∀ point, gain point =
        (cutAfter lane (Shape.enumerate shape)).foldr
          (fun other total => Real.ENNReal.mul
            (laneMassAt valuesSafe bodySafe other point (encode x)) total) Real.ENNReal.one := by
      intro point
      change Real.ENNReal.finite (meaning _ weightSafe (point, lane, encode x)) = _
      rw [prefixWeight_apply laneSafe weightSafe point lane (encode x)]
      simp only [laneMass]
      rfl
    have priorAt : meaning prior priorSafe (encode x) =
        SFinite.weight (Density.Law.sectionWeight priorDensity.witness x) (reference x) :=
      (congrArg (fun target => Hom.apply target (encode x)) priorReading).symm.trans
        (priorDensity.satisfaction x)
    change meaning (platePrefix prior values body) prefixSafe (lane, encode x) = _
    rw [platePrefix_law priorSafe valuesSafe bodySafe prefixSafe lane (encode x)]
    change SFinite.bind (meaning prior priorSafe (encode x))
      (Ch.Meaning.Fold.Rule.Fold.rest _ stepSafe (encode x) _) = _
    rw [priorAt]
    have folded : SFinite.bind
        (SFinite.weight (Density.Law.sectionWeight priorDensity.witness x) (reference x))
        (Ch.Meaning.Fold.Rule.Fold.rest _ stepSafe (encode x) (cutAfter lane (Shape.enumerate shape))) =
        SFinite.weight gain
          (SFinite.weight (Density.Law.sectionWeight priorDensity.witness x) (reference x)) := by
      rw [SFinite.weight_apply]
      refine SFinite.bind_congr rfl fun point => ?_
      rw [plateRest valuesSafe bodySafe stepSafe (encode x)]
      exact congrArg (fun weight => SFinite.scale (space shared)
        (weight, SFinite.pure (space shared) point)) (gainAt point).symm
    rw [folded, SFinite.weight_weight]
    refine congrArg (fun density => SFinite.weight density (reference x)) (Hom.ext fun point => ?_)
    show Real.ENNReal.mul (Density.Law.sectionWeight priorDensity.witness x point)
        (gain point) =
      Real.ENNReal.finite (meaning scalar.value scalar.safe
        ((point, lane, encode x) : (environment (shared :: .index shape :: context)).Carrier))
    have renamedSafe : Safe (priorDensity.exhibit.value.rename
        (Renaming.lift (Renaming.weaken (.index shape)))) Measure.Set.univ :=
      Safe.rename _ _ priorDensity.exhibit.safe
    refine Eq.trans ?_ (congrArg Real.ENNReal.finite
      (Ch.Meaning.Safe.Values.binary_apply _ _ _ scalar.safe renamedSafe weightSafe
        ((point, lane, encode x) :
          (environment (shared :: .index shape :: context)).Carrier))).symm
    change _ = Real.ENNReal.finite (Real.NNReal.mul
      (meaning _ renamedSafe
        ((point, lane, encode x) : (environment (shared :: .index shape :: context)).Carrier))
      (meaning _ weightSafe
        ((point, lane, encode x) : (environment (shared :: .index shape :: context)).Carrier)))
    rw [← Real.ENNReal.finite_mul_finite,
      rename_at priorDensity.exhibit.value priorDensity.exhibit.safe _ renamedSafe
        ((point, lane, encode x) : (environment (shared :: .index shape :: context)).Carrier)
        ((point, encode x) : (environment (shared :: context)).Carrier)
        fun boundVar => by cases boundVar <;> rfl]
    exact congrArg (fun weight => Real.ENNReal.mul weight (gain point))
      (priorDensity.realization x point).symm

/-- IBIS with a refresh after every lane. The refresh is an invariant kernel
for the prefix model at every lane, so it keeps what the population targets
after that lane. -/
@[macro_inline] def ibisRefreshedAt {encode : Hom X (environment context)} {count : Nat}
    [NeZero count] {prior : Code context .sfin shared} (threshold : Probability.Discrete.NNRat)
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (valuesPure : Pure values)
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode shared count) prior)
    (mass : IntegralAnswer
      (Hom.comp (laneEncoding valuesSafe)
        (Weighted.Law.extendEncoding shared
          (Weighted.Law.extendEncoding (.index shape) encode)))
      body fun _ => Real.ENNReal.one)
    (move : Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt
        (Weighted.Law.extendEncoding (.index shape) encode) shared)
      (platePrefix prior values body)) :
    Core.Law.LawAnswer (SMC.Population.Law.weightedPopulationAt encode shared count)
      (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body)) :=
  have stepSafe : Safe ((plateStep values body).rename Ch.Meaning.Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ (plateStep_safe valuesSafe bodySafe)
  have refreshSafe : Safe move.exhibit Measure.Set.univ := by
    obtain ⟨safe, _⟩ := move.realization
    exact safe
  plateAt priorSafe valuesSafe bodySafe
    (SMC.Population.Fold.refreshedAt priorSafe stepSafe (plateRows_safe shape) refreshSafe
      population
      (SMC.Population.Step.ready (SMC.Population.Resample.whenStepAt count threshold)
        (SMC.Population.Bind.stepAt count
          (Weighted.Law.swapAt (laneStepAt valuesSafe valuesPure mass))))
      (SMC.Population.Rejuvenate.kernelStepAt count refreshSafe)
      fun x visited value remaining path => by
        have enumerated : Shape.enumerate shape = visited ++ value :: remaining :=
          (plateRows_decode shape (plateRows_safe shape) (encode x)).symm.trans path
        have fresh : value ∉ visited := fun member =>
          (List.nodup_append.mp (enumerated ▸ Syntax.Shape.enumerate_nodup shape)).2.2 _ member _
            (List.Mem.head _) rfl
        have cut : cutAfter value (Shape.enumerate shape) = visited ++ [value] := by
          rw [enumerated]
          exact cutAfter_reached value visited remaining fresh
        have prefixSafe := platePrefix_safe priorSafe valuesSafe bodySafe
        have reached := (platePrefix_law priorSafe valuesSafe bodySafe prefixSafe value
          (encode x)).trans (by rw [cut])
        obtain ⟨_, reading⟩ := move.realization
        have fixed := move.satisfaction
        rw [reading, move.target_of (Core.Law.lawDenotation _ prefixSafe)] at fixed
        have fixedAt := fixed (value, x)
        change SFinite.bind (meaning (platePrefix prior values body) prefixSafe (value, encode x)) _ =
          meaning (platePrefix prior values body) prefixSafe (value, encode x) at fixedAt
        rw [reached] at fixedAt
        exact fixedAt)

/-- Law-level IBIS rule (`weightedPopulationAt encode shared count`) for a
collapsed `vmap` plate at any parameter encoding `encode`: runs a
threshold-triggered sequential particle filter across `shape`'s lanes starting
from an initial `count`-particle `population` for `prior` and weighting each
lane by `body`'s exact `mass`.

Requires `threshold : NNRat`, safety/purity proofs for `prior`, `values`, and
`body`, a `weightedPopulationAt` answer for `prior`, and an `IntegralAnswer`
of `1` for `body` at every lane.

Underlying law-level rule wrapped by the surface rule `ibis`. Surface scripts
write `apply_rule ibis (threshold := ...)` on `WeightedSampler ... (count := n)`. -/
@[api rules, macro_inline] def ibisAt {encode : Hom X (environment context)} {count : Nat} [NeZero count]
    {prior : Code context .sfin shared} (threshold : Probability.Discrete.NNRat)
    (priorSafe : Safe prior Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (valuesPure : Pure values)
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode shared count) prior)
    (mass : IntegralAnswer
      (Hom.comp (laneEncoding valuesSafe)
        (Weighted.Law.extendEncoding shared
          (Weighted.Law.extendEncoding (.index shape) encode)))
      body fun _ => Real.ENNReal.one) :
    Core.Law.LawAnswer (SMC.Population.Law.weightedPopulationAt encode shared count)
      (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body)) :=
  plateAt priorSafe valuesSafe bodySafe
    (SMC.Population.Filter.filterAt threshold (plateRows_safe shape) population
      (laneStepAt valuesSafe valuesPure mass))

end Rules

end RePPL.Inference.SMC.IBIS

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
