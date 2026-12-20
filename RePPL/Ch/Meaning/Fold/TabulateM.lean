module

public import RePPL.Ch.Surface.Derived.TabulateM
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Rewrite.Global
public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Surface.Derived.Unroll
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # The law of a sequential tabulate

A shape fold draws one entry at a time. `tabulateM_embed` gives its
product law for a probability or an s-finite measure. The environment is
fixed throughout the fold and can contain functions. This yields the law
of unrolling a `vmap` and, when entries return values, the law of a
returned tabulation.
-/

namespace RePPL.Ch.Meaning.Fold.TabulateM

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding
open RePPL.Ch.Surface.Derived.TabulateM
open RePPL.Ch.Surface.Derived.Unroll (laneAt)
open RePPL.Ch.Surface.Derived.Fold (unit)

variable {context : Ctx} {shape : Shape} {ty : Ty}

@[safe_rule] theorem lanes_safe : Safe (lanes (context := context) shape) Measure.Set.univ :=
  Safe.nullary _

theorem lanes_apply (input : (Space.Types.environment context).Carrier) :
    FirstOrder.List.decode (Safe.Meaning.meaning (lanes (context := context) shape) lanes_safe input) =
      Shape.enumerate shape :=
  (congrArg FirstOrder.List.decode (Safe.Rules.nullary_apply (.positions shape) lanes_safe input)).trans
    (FirstOrder.List.decode_encode _)

@[safe_rule] theorem write_safe : Safe (write (context := context) (shape := shape) (ty := ty)) Measure.Set.univ :=
  Safe.tabulate (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
    (Safe.tensorIndex (Safe.var _) (Safe.var _)))

theorem write_apply (input : (Space.Types.environment context).Carrier)
    (values : (Space.Types.space (.tensor shape ty)).Carrier) (value : (Space.Types.space ty).Carrier)
    (lane index : Shape.Index shape) :
    Safe.Meaning.meaning (write (context := context)) write_safe (value, lane, values, input) index =
      cond (Shape.indexEqual shape index lane) value (values index) := by
  unfold write
  erw [Safe.Values.tabulate_apply _ _
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
        (Safe.tensorIndex (Safe.var _) (Safe.var _))),
    Safe.Values.ite_apply _ _ _ _ (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
      (Safe.tensorIndex (Safe.var _) (Safe.var _)),
    Safe.Rules.indexEq_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _)]
  simp only [Safe.Values.var_apply]
  rfl

/-- The tensor after writing `value` into `lane`. -/
noncomputable def written (values : (Space.Types.space (.tensor shape ty)).Carrier) (lane : Shape.Index shape)
    (value : (Space.Types.space ty).Carrier) : (Space.Types.space (.tensor shape ty)).Carrier :=
  Safe.Meaning.meaning (write (context := [])) write_safe (value, lane, values, ())

theorem written_apply (values : (Space.Types.space (.tensor shape ty)).Carrier) (lane : Shape.Index shape)
    (value : (Space.Types.space ty).Carrier) (index : Shape.Index shape) :
    written values lane value index = cond (Shape.indexEqual shape index lane) value (values index) :=
  write_apply (context := []) () values value lane index

theorem write_eq_written (input : (Space.Types.environment context).Carrier)
    (values : (Space.Types.space (.tensor shape ty)).Carrier) (value : (Space.Types.space ty).Carrier)
    (lane : Shape.Index shape) :
    Safe.Meaning.meaning (write (context := context)) write_safe (value, lane, values, input) =
      written values lane value :=
  Hom.ext fun index => (write_apply input values value lane index).trans (written_apply values lane value index).symm

theorem step_safe_of_entry {grade : Grade} {entry : Code (.index shape :: context) grade ty}
    (entrySafe : Safe entry Measure.Set.univ) : Safe (step entry) Measure.Set.univ :=
  Rule.Fold.seq_safe (Safe.rename entry atLane entrySafe) (Rule.Fold.unit_safe write_safe)

@[trust_claim, safe_rule] theorem tabulateM_safe {grade : Grade}
    {entry : Code (.index shape :: context) grade ty} {seed : Val context (.tensor shape ty)}
    (entrySafe : Safe entry Measure.Set.univ) (seedSafe : Safe seed Measure.Set.univ) :
    Safe (tabulateM entry seed) Measure.Set.univ :=
  Rule.Fold.foldM_safe (Rule.Fold.unit_safe seedSafe) (step_safe_of_entry entrySafe) lanes_safe

section Product

variable {grade : Grade} {entry : Code (.index shape :: context) grade ty}

/-- The embedded law of an entry at a fixed index, parametrized by the surrounding environment. -/
@[trust_claim] noncomputable def fromLane (valid : Safe entry Measure.Set.univ) (lane : Shape.Index shape) :
    Hom (Space.Types.environment context) (SFinite.object (Space.Types.space ty)) :=
  Hom.comp (Space.Monad.Laws.embed grade _)
    (Hom.comp (Safe.Meaning.meaning entry valid)
      (Space.pairLeft (Space.Types.space (.index shape)) _ lane))

private theorem rest_product (valid : Safe entry Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (n : Nat) (lanes : Fin n → Shape.Index shape)
    (initial : (Space.Types.space (.tensor shape ty)).Carrier)
    (finish : Hom (Space.pi fun _ : Fin n => Space.Types.space ty)
      (Space.Types.space (.tensor shape ty)))
    (fills : ∀ row (i : Fin n), finish row (lanes i) = row i)
    (untouched : ∀ row index, (∀ i, lanes i ≠ index) → finish row index = initial index) :
    Rule.Fold.rest (step entry) (step_safe_of_entry valid) input (List.ofFn lanes) initial =
      SFinite.map finish (SFinite.sequence n (fun i => fromLane valid (lanes i)) input) := by
  induction n generalizing initial with
  | zero =>
    rw [List.ofFn_zero, SFinite.sequence_zero]
    refine Eq.trans ?_ (SFinite.map_pure finish (fun i => i.elim0)).symm
    exact (FirstOrder.Fold.kernel_nil_apply _ initial).trans
      (congrArg (SFinite.pure _) (Hom.ext fun index => (untouched _ index (fun i => i.elim0)).symm))
  | succ n ih =>
    have renamed := Safe.rename _ (atLane (ty := ty)) valid
    have body := Rule.Fold.unit_safe (grade := grade)
      (write_safe (context := context) (shape := shape) (ty := ty))
    rw [List.ofFn_succ, Rule.Fold.rest_cons]
    refine (congrArg (fun law => SFinite.bind law _) (Rule.Fold.seq_embed _ _
      (step_safe_of_entry valid) renamed body (lanes 0, initial, input))).trans ?_
    rw [SFinite.bind_assoc, SFinite.sequence_succ, SFinite.product_apply,
      SFinite.map_bind, SFinite.map_bind]
    refine SFinite.bind_congr ?_ fun value => ?_
    · exact congrArg (Space.Monad.Laws.embed grade _).toFun
        (Safe.Meaning.rename_at _ valid _ renamed _ (lanes 0, input) fun x => by cases x <;> rfl)
    · simp only [Hom.comp_apply]
      change SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space (.tensor shape ty))
        (Safe.Meaning.meaning _ body (value, lanes 0, initial, input))) _ = _
      rw [Rule.Fold.unit_embed _ body write_safe, SFinite.pure_bind, write_eq_written]
      let add := Hom.comp (SFinite.cons (Space.Types.space ty) n) (Space.pairLeft _ _ value)
      refine (ih (fun i => lanes i.succ) _ (Hom.comp finish add)
        (fun row i => fills (add row) i.succ) ?_).trans ?_
      · intro row index missing
        rw [written_apply]
        by_cases h : index = lanes 0
        · subst index
          rw [Shape.indexEqual_iff.mpr rfl]
          exact fills (add row) 0
        · have unequal : Shape.indexEqual shape index (lanes 0) = false := by
            cases eq : Shape.indexEqual shape index (lanes 0)
            · rfl
            · exact (h (Shape.indexEqual_iff.mp eq)).elim
          rw [unequal]
          exact untouched (add row) index (Fin.cases (Ne.symm h) missing)
      · rw [SFinite.map_comp_apply]
        exact (SFinite.map_comp_apply (Hom.comp finish (SFinite.cons _ n))
          (Space.pairLeft _ _ value) (SFinite.sequence n (fun i => fromLane valid (lanes i.succ)) input)).symm

/-- A shape fold drawing one entry at every index has the product law of those entries.
All positions are overwritten, including when the shape is a scalar. -/
@[trust_claim] theorem tabulateM_embed (valid : Safe entry Measure.Set.univ)
    {seed : Val context (.tensor shape ty)} (start : Safe seed Measure.Set.univ)
    (safe : Safe (tabulateM entry seed) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space (.tensor shape ty))
        (Safe.Meaning.meaning _ safe input) =
      SFinite.map (Space.Tensor.ofEntries shape ty)
        (Space.Tensor.Laws.product .sfin shape (fromLane valid) input) := by
  unfold tabulateM
  rw [Rule.foldM_embed _ _ _ safe (Rule.Fold.unit_safe start) (step_safe_of_entry valid) lanes_safe,
    Rule.Fold.unit_embed _ _ start, SFinite.pure_bind, lanes_apply, Shape.enumerate_positions,
    Space.Tensor.Laws.product_flat]
  refine (rest_product valid input (Shape.size shape) (Shape.unposition shape) _
    (Hom.comp (Space.Tensor.ofEntries shape ty)
      (Space.Tensor.Laws.readPositions shape (Space.Types.space ty))) ?_ ?_).trans ?_
  · intro row i
    exact congrArg row (Shape.position_unposition shape i)
  · intro row index missing
    exact (missing (Shape.position shape index) (Shape.unposition_position shape index)).elim
  · exact (SFinite.map_comp_apply (Space.Tensor.ofEntries shape ty)
      (Space.Tensor.Laws.readPositions shape (Space.Types.space ty)) _).symm

variable {arg : Ty} {values : Val context (.tensor shape arg)}
  {body : Code (arg :: context) grade ty}

private theorem laneAt_safe (valid : Safe values Measure.Set.univ) :
    ∀ {b} (bound : Var (arg :: context) b), Safe (laneAt values (.var .head) bound) Measure.Set.univ
  | _, .head => Safe.tensorIndex (Safe.rename _ _ valid) (Safe.var _)
  | _, .tail _ => Safe.var _

/-- Reading the indexed input in place of a lane argument preserves safety. -/
theorem indexed_safe {judgment : Judgment} {phrase : Phrase (arg :: context) judgment}
    (valuesSafe : Safe values Measure.Set.univ) (valid : Safe phrase Measure.Set.univ) :
    Safe (phrase.subst (laneAt values (.var .head))) Measure.Set.univ :=
  Safe.subst phrase _ (laneAt_safe valuesSafe) valid

/-- The substituted phrase at a position reads the original phrase at the corresponding input. -/
theorem indexed_apply {judgment : Judgment} {phrase : Phrase (arg :: context) judgment}
    (valuesSafe : Safe values Measure.Set.univ) (valid : Safe phrase Measure.Set.univ)
    (indexed : Safe (phrase.subst (laneAt values (.var .head))) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (index : Shape.Index shape) :
    Safe.Meaning.meaning _ indexed (index, input) =
      Safe.Meaning.meaning _ valid (Safe.Meaning.meaning _ valuesSafe input index, input) := by
  refine Safe.Meaning.subst_at phrase valid _ (laneAt_safe valuesSafe) indexed _ _ ?_
  intro b boundVar
  cases boundVar with
  | head =>
    have moved := Safe.rename _ (Renaming.weaken (.index shape)) valuesSafe
    refine (Safe.Rules.tensorIndex_apply _ (.var .head) (laneAt_safe valuesSafe .head)
      moved (Safe.var .head) _).trans ?_
    rw [Safe.Values.var_apply]
    exact congrArg (fun tensor : (Space.Types.space (.tensor shape arg)).Carrier => tensor index)
      (Safe.Meaning.rename_at values valuesSafe _ moved (index, input) input (fun _ => rfl))
  | tail rest => exact Safe.Values.var_apply (.tail rest) (laneAt_safe valuesSafe (.tail rest)) _

/-- Sequential tabulation preserves a map's law under any environment.
A caller supplies a seed value, so initialization needs no extra draw. -/
@[trust_claim] theorem unroll_lawRefines {seed : Val context (.tensor shape ty)}
    (valuesSafe : Safe values Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (start : Safe seed Measure.Set.univ) :
    Rewrite.LawRefines (.vmap values body) (Surface.Derived.Unroll.unroll values body seed) := by
  have indexed := indexed_safe valuesSafe bodySafe
  have ready := tabulateM_safe indexed start
  have mapped := Safe.vmap valuesSafe (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
  refine Rewrite.LawRefines.of_everywhere mapped ready (Hom.ext fun input => ?_)
  apply Space.Monad.Laws.embed_injective
  refine (tabulateM_embed indexed start ready input).trans ?_
  rw [Safe.Values.vmap_apply _ _ mapped valuesSafe bodySafe,
    Space.Laws.embed_map, Space.Laws.embed_product]
  refine congrArg (SFinite.map _).toFun
    (Space.Tensor.Laws.product_congr_at .sfin shape _ _ fun index => ?_)
  exact congrArg (Space.Monad.Laws.embed grade _).toFun
    (indexed_apply valuesSafe bodySafe indexed input index)

end Product

section Unit

variable {grade : Grade} (entry : Val (.index shape :: context) ty)

/-- A sequential tabulate whose entry returns a value is the `tabulate` of
that value: its law is the point mass there, whatever the seed. -/
@[trust_claim] theorem tabulateM_unit_embed (entrySafe : Safe entry Measure.Set.univ) (seed : Val context (.tensor shape ty))
    (seedSafe : Safe seed Measure.Set.univ)
    (safe : Safe (tabulateM (unit (grade := grade) entry) seed) Measure.Set.univ)
    (tabulateSafe : Safe (Phrase.tabulate entry) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space (.tensor shape ty))
        (Safe.Meaning.meaning (tabulateM (unit (grade := grade) entry) seed) safe input) =
      SFinite.pure _ (Safe.Meaning.meaning (Phrase.tabulate entry) tabulateSafe input) := by
  let read (i : Shape.Index shape) := Hom.comp (Safe.Meaning.meaning entry entrySafe)
    (Space.pairLeft (Space.Types.space (.index shape)) _ i)
  rw [tabulateM_embed (Rule.Fold.unit_safe entrySafe) seedSafe safe,
    Space.Tensor.Laws.product_congr_at (rightPoint := input) .sfin shape _
      (fun i => Hom.comp (SFinite.unit _) (read i)) ?_,
    Space.Tensor.Laws.product_pure]
  · refine (SFinite.map_pure (Space.Tensor.ofEntries shape ty) (fun index => read index input)).trans ?_
    refine congrArg (SFinite.pure _) (Hom.ext fun i => ?_)
    exact (Safe.Values.tabulate_apply _ tabulateSafe entrySafe input i).symm
  · exact fun i => Rule.Fold.unit_embed (grade := grade) _ (Rule.Fold.unit_safe entrySafe) entrySafe (i, input)

theorem first_safe (entrySafe : Safe entry Measure.Set.univ) (first : Shape.Index shape) :
    Safe (entry.subst (atFirst first)) Measure.Set.univ :=
  Safe.subst entry (atFirst first) (fun boundVar => by
    cases boundVar
    · exact Safe.literal _ _
    · exact Safe.var _) entrySafe

theorem underFirst_safe (entrySafe : Safe entry Measure.Set.univ) :
    Safe (entry.rename (underFirst (ty := ty))) Measure.Set.univ :=
  Safe.rename _ _ entrySafe

theorem seededRest_safe (entrySafe : Safe entry Measure.Set.univ) :
    Safe (tabulateM (unit (grade := grade) (entry.rename (underFirst (ty := ty))))
      (.tabulate (.var (.tail .head)))) Measure.Set.univ :=
  tabulateM_safe (Rule.Fold.unit_safe (underFirst_safe entry entrySafe))
    (Safe.tabulate (Safe.var _))

theorem seeded_safe (entrySafe : Safe entry Measure.Set.univ) (first : Shape.Index shape) :
    Safe (seeded (grade := grade) entry first) Measure.Set.univ :=
  Rule.Fold.seq_safe (Rule.Fold.unit_safe (first_safe entry entrySafe first)) (seededRest_safe entry entrySafe)

/-- A seeded sequential tabulate is the `tabulate` of its entry: the value
bound at `first` only seeds lanes that are all overwritten. -/
theorem seeded_embed (entrySafe : Safe entry Measure.Set.univ) (first : Shape.Index shape)
    (tabulateSafe : Safe (Phrase.tabulate entry) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space (.tensor shape ty))
        (Safe.Meaning.meaning (seeded (grade := grade) entry first) (seeded_safe entry entrySafe first) input) =
      SFinite.pure _ (Safe.Meaning.meaning (Phrase.tabulate entry) tabulateSafe input) := by
  have firstSafe := Rule.Fold.unit_safe (grade := grade) (first_safe entry entrySafe first)
  have restSafe := seededRest_safe (grade := grade) entry entrySafe
  have renamedSafe := underFirst_safe entry entrySafe
  have renamedTabulate : Safe (Phrase.tabulate (entry.rename (underFirst (ty := ty)))) Measure.Set.univ :=
    Safe.tabulate (Safe.safe_restrict _ (fun _ _ => trivial) renamedSafe)
  refine (Rule.Fold.seq_embed _ _ (seeded_safe entry entrySafe first) firstSafe restSafe _).trans ?_
  rw [Rule.Fold.unit_embed _ firstSafe (first_safe entry entrySafe first), SFinite.pure_bind]
  show (Space.Monad.Laws.embed grade (Space.Types.space (.tensor shape ty)))
    (Safe.Meaning.meaning _ restSafe (_, input)) = _
  rw [tabulateM_unit_embed _ renamedSafe _ (Safe.tabulate (Safe.var _)) restSafe renamedTabulate]
  refine congrArg (SFinite.pure _) (Hom.ext fun index => ?_)
  rw [Safe.Values.tabulate_apply _ _ renamedSafe, Safe.Values.tabulate_apply _ _ entrySafe]
  exact Safe.Meaning.rename_at entry entrySafe _ renamedSafe _ _ fun boundVar => by cases boundVar <;> rfl

/-- A returned `tabulate` rewrites to the sequential tabulate of its entry,
seeded by the entry at any index. -/
@[trust_claim] theorem ret_tabulate_lawRefines (entrySafe : Safe entry Measure.Set.univ)
    (first : Shape.Index shape) :
    Rewrite.LawRefines (Phrase.ret (Phrase.tabulate entry)) (seeded (grade := .prob) entry first) := by
  intro region safe
  have tabulateSafe : Safe (Phrase.tabulate entry) Measure.Set.univ :=
    Safe.tabulate (Safe.safe_restrict _ (fun _ _ => trivial) entrySafe)
  have everywhere : Safe (Phrase.ret (Phrase.tabulate entry)) Measure.Set.univ := Safe.ret tabulateSafe
  have codeSafe := seeded_safe (grade := .prob) entry entrySafe first
  refine ⟨Safe.safe_restrict _ (fun _ _ => trivial) codeSafe, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _ codeSafe, Safe.Meaning.meaningOn_eq_meaning _ everywhere]
  exact Space.Monad.Laws.embed_injective _ _
    ((seeded_embed entry entrySafe first tabulateSafe point.val).trans
      (Rule.Fold.unit_embed (grade := .prob) _ everywhere tabulateSafe point.val).symm)

end Unit

end RePPL.Ch.Meaning.Fold.TabulateM
