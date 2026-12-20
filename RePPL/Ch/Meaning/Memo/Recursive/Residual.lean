module

public import RePPL.Ch.Meaning.Memo.Recursive.Model
public import RePPL.Ch.Meaning.FirstOrder.Values

@[expose] public section

set_option autoImplicit false

/-!
# The residual of a recursive table, read as laws

A recursive table's residual at a masked table is a quasi-Borel law
(`Space.RecursiveMemo.residual`). On the table's measurable carrier it is the
residual kernel (`lintegral_residual_embed`), so the residual's laws transfer
to integrals of s-finite kernels against it: a shown key reads its shown value
(`bind_held`), a hidden key is drawn by the body from the table below it, then
the residual above (`bind_split`), and fixing a key leaves the residual above
it (`bind_pin`). A hidden key whose body law is the same at every table
agreeing with the masked table is drawn once from that law and then fixed
(`bind_answered`).
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type

attribute [local instance] Classical.propDecidable

variable {key result : Ty} (keyed : Key key) (output : Syntax.FirstOrder result)
  {ι : Type} (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
  {parameter : Space SFinite.realSource}
  (source : Hom (Space.product (Space.Types.space key)
      (Space.product (Space.Types.space (Masked key result)) parameter))
    (Space.Monad.laws .prob (Space.Types.space result)))

/-- The residual kernel on raw keys and masked tables, at an outer point. -/
noncomputable abbrev rawResidual (point : parameter.Carrier) :=
  Measure.Kernel.Residual.residual order rank
    (QuasiBorel.Probability.recursiveKeyed (keyed.enumeration Carrier.Base.base).encode
      (Space.Countable.encode_injective keyed) keyed.firstOrder.singleton_measurable)
    (QuasiBorel.Probability.recursiveSelection (keyed.enumeration Carrier.Base.base).encode
      (Space.Countable.encode_injective keyed) keyed.firstOrder.standardBorel output.standardBorel
      Measure.StandardBorel.unit (Hom.constant _ parameter point)
      (Space.RecursiveMemo.body keyed output source))

/-- The residual's law on the table's measurable carrier is the residual kernel. -/
theorem residual_lawMeasure (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) :
    FirstOrder.Values.lawMeasure .prob (.memo keyed output)
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)) =
      rawResidual keyed output order rank source point
        ((), Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked) := by
  have inverse : Hom.comp (Space.Comparison.toAtomic (.memo keyed output))
      (Space.Comparison.ofAtomic (.memo keyed output)) = Hom.identity _ :=
    Hom.ext (Space.Comparison.toAtomic_ofAtomic (.memo keyed output))
  show (QuasiBorel.Probability.StandardBorel.toGiry (Syntax.FirstOrder.memo keyed output).standardBorel
    ((QuasiBorel.Probability.map (Space.Comparison.toAtomic (.memo keyed output)))
      ((QuasiBorel.Probability.map (Space.Comparison.ofAtomic (.memo keyed output)))
        (QuasiBorel.Probability.recursiveResidual order rank _ _ _ _ _ _
          (point, Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked))))).val = _
  change (QuasiBorel.Probability.StandardBorel.toGiry _
    ((Hom.comp (QuasiBorel.Probability.map _) (QuasiBorel.Probability.map _)) _)).val = _
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
  rw [QuasiBorel.Probability.toGiry_presentation _
    (Measure.StandardBorel.piOfNatInjection (keyed.enumeration Carrier.Base.base).encode
      (Space.Countable.encode_injective keyed) fun _ => output.standardBorel)]
  exact QuasiBorel.Probability.toGiry_recursiveResidual _ _ _ _ _ _ _ _ _ _

theorem lintegral_residual_embed (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space (.arrow key result)) (SFinite.object codomain))
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    Measure.lintegral (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked))).val
        (fun table => (kernel table).val set) =
      Measure.lintegral (rawResidual keyed output order rank source point
          ((), Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked))
        (fun table => (kernel (Space.Comparison.ofAtomic (.memo keyed output) table)).val set) := by
  rw [FirstOrder.Values.lintegral_embed (.memo keyed output) _ kernel measurable, residual_lawMeasure]
  rfl

/-- Two binds of s-finite laws are equal when they integrate every measurable set alike. -/
theorem bind_eq_of_lintegral {domain domain' codomain : Space SFinite.realSource}
    {law : SFinite.Law domain} {law' : SFinite.Law domain'}
    {kernel : Hom domain (SFinite.object codomain)} {kernel' : Hom domain' (SFinite.object codomain)}
    (equal : ∀ set, codomain.toMeasurable.Measurable set →
      Measure.lintegral law.val (fun point => (kernel point).val set) =
        Measure.lintegral law'.val (fun point => (kernel' point).val set)) :
    SFinite.bind law kernel = SFinite.bind law' kernel' := by
  refine SFinite.Law.ext (Measure.Measure.ext fun set (measurable : codomain.toMeasurable.Measurable set) => ?_)
  rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable),
    Measure.Measure.bind_apply _ _ (by exact measurable)]
  exact equal set measurable

/-- A table read at a point. -/
noncomputable def tableAt (point : (Space.Types.space key).Carrier) :
    Hom (Space.Types.space (.arrow key result)) (Space.Types.space result) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ point))

theorem tableAt_ofAtomic (point : (Space.Types.space key).Carrier)
    (table : key.denote Carrier.Base.base → result.denote Carrier.Base.base) :
    tableAt (result := result) point (Space.Comparison.ofAtomic (.memo keyed output) table) =
      Space.Comparison.ofAtomic output (table (Space.Comparison.toAtomic keyed.firstOrder point)) :=
  rfl

theorem toAtomic_masked_apply (masked : (Space.Types.space (Masked key result)).Carrier)
    (point : (Space.Types.space key).Carrier) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked
        (Space.Comparison.toAtomic keyed.firstOrder point) =
      Space.Comparison.toAtomic (.sum .unit output) (masked point) := by
  show Space.Comparison.toAtomic (.sum .unit output)
    (masked (Space.Comparison.ofAtomic keyed.firstOrder (Space.Comparison.toAtomic keyed.firstOrder point))) = _
  rw [Space.Comparison.ofAtomic_toAtomic]

/-- A shown key reads its shown value. -/
theorem bind_held (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier)
    (shown : (Space.Types.space result).Carrier) (fixed : masked at_ = Sum.inr shown)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
      (SFinite.object codomain)) :
    SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)))
        (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _))) =
      SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)))
        (Hom.comp kernel (Space.pair (Hom.constant _ _ shown) (Hom.identity _))) := by
  refine bind_eq_of_lintegral fun set measurable => ?_
  rw [lintegral_residual_embed keyed output order rank source point masked _ measurable,
    lintegral_residual_embed keyed output order rank source point masked _ measurable]
  refine Measure.Kernel.Residual.lintegral_residual_congr order rank _ _ ()
    (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked)
    (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _)))
        (Space.Comparison.ofAtomic (.memo keyed output))) measurable)
    (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp (Hom.comp kernel (Space.pair (Hom.constant _ _ shown) (Hom.identity _)))
        (Space.Comparison.ofAtomic (.memo keyed output))) measurable) fun table agrees => ?_
  have read : table (Space.Comparison.toAtomic keyed.firstOrder at_) =
      Space.Comparison.toAtomic output shown :=
    agrees _ _ ((toAtomic_masked_apply keyed output masked at_).trans (by rw [fixed]; rfl))
  show (kernel (tableAt (result := result) at_ (Space.Comparison.ofAtomic (.memo keyed output) table),
      Space.Comparison.ofAtomic (.memo keyed output) table)).val set =
    (kernel (shown, Space.Comparison.ofAtomic (.memo keyed output) table)).val set
  rw [tableAt_ofAtomic keyed output, read, Space.Comparison.ofAtomic_toAtomic]

/-- A table masked to the keys ranked below a bound. -/
noncomputable def lowerAt (bound : ι) :
    Hom (Space.Types.space (.arrow key result)) (Space.Types.space (Masked key result)) :=
  Hom.comp (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)))
    (Hom.comp (Hom.ofMeasurable (source := Measure.Real.borel)
        (Measure.Kernel.lowerTable_measurable (target := output.space) order rank bound))
      (Space.Comparison.toAtomic (.memo keyed output)))

theorem lowerAt_ofAtomic (bound : ι) (table : key.denote Carrier.Base.base → result.denote Carrier.Base.base) :
    lowerAt keyed output order rank bound (Space.Comparison.ofAtomic (.memo keyed output) table) =
      Space.Comparison.ofAtomic (.memo keyed (.sum .unit output))
        (Measure.Kernel.lowerTable order rank bound table) := by
  show Space.Comparison.ofAtomic (.memo keyed (.sum .unit output))
    (Measure.Kernel.lowerTable order rank bound
      (Space.Comparison.toAtomic (.memo keyed output) (Space.Comparison.ofAtomic (.memo keyed output) table))) = _
  rw [Space.Comparison.toAtomic_ofAtomic]

/-- A masked table with the keys below a key's rank replaced by a lower table,
and the key fixed to a value. -/
noncomputable def pinOverlay (masked : (Space.Types.space (Masked key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier) :
    Hom (Space.product (Space.Types.space (Masked key result)) (Space.Types.space result))
      (Space.Types.space (Masked key result)) :=
  Hom.comp (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)))
    (Hom.comp (Hom.ofMeasurable (source := Measure.Real.borel)
        (Measure.Kernel.Residual.pin_overlay_measurable (target := output.space) order rank
          (Space.Comparison.toAtomic keyed.firstOrder at_)
          (rank (Space.Comparison.toAtomic keyed.firstOrder at_))
          (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked)))
      (Space.Comparison.toAtomic (.product (.memo keyed (.sum .unit output)) output)))

/-- The residual above a key, given the table below it and the key's value. -/
noncomputable def above (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier) :
    Hom (Space.product (Space.Types.space (Masked key result)) (Space.Types.space result))
      (Space.Monad.laws .prob (Space.Types.space (.arrow key result))) :=
  Hom.comp (Space.RecursiveMemo.residual keyed output order rank source)
    (Space.pair (Hom.constant _ _ point) (pinOverlay keyed output order rank masked at_))

/-- Continue at the key's value after the residual above the key. -/
noncomputable def aboveThen (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
      (SFinite.object codomain)) :
    Hom (Space.product (Space.Types.space (Masked key result)) (Space.Types.space result))
      (SFinite.object codomain) :=
  SFinite.bindContext
    (Hom.comp (Space.Monad.Laws.embed .prob _) (above keyed output order rank source point masked at_))
    (Hom.comp kernel (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _)))

/-- Draw the key's value from the body at the table below it, then continue. -/
noncomputable def drawThen (point : parameter.Carrier) (at_ : (Space.Types.space key).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space (Masked key result)) (Space.Types.space result))
      (SFinite.object codomain)) :
    Hom (Space.Types.space (Masked key result)) (SFinite.object codomain) :=
  SFinite.bindContext
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp source (Space.pair (Hom.constant _ _ at_) (Space.pair (Hom.identity _) (Hom.constant _ _ point)))))
    kernel

theorem lintegral_body (point : parameter.Carrier) (at_ : key.denote Carrier.Base.base)
    (lower : Measure.Kernel.Masked (key.denote Carrier.Base.base) (result.denote Carrier.Base.base))
    {codomain : Space SFinite.realSource} (kernel : Hom (Space.Types.space result) (SFinite.object codomain))
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    Measure.lintegral
        (QuasiBorel.Probability.recursiveBodyKernel (keyed.enumeration Carrier.Base.base).encode
          (Space.Countable.encode_injective keyed) keyed.firstOrder.standardBorel output.standardBorel
          Measure.StandardBorel.unit (Hom.constant _ parameter point)
          (Space.RecursiveMemo.body keyed output source) (at_, lower, ()))
        (fun value => (kernel (Space.Comparison.ofAtomic output value)).val set) =
      Measure.lintegral (Space.Monad.Laws.embed .prob _
          (source (Space.Comparison.ofAtomic keyed.firstOrder at_,
            Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower, point))).val
        (fun value => (kernel value).val set) := by
  rw [FirstOrder.Values.lintegral_embed output _ kernel measurable]
  rfl

/-- The raw keys of the residual kernel. -/
noncomputable abbrev rawKeyed :=
  QuasiBorel.Probability.recursiveKeyed (keyed.enumeration Carrier.Base.base).encode
    (Space.Countable.encode_injective keyed) keyed.firstOrder.singleton_measurable

/-- The raw randomizer of the residual kernel. -/
noncomputable abbrev rawSelection (point : parameter.Carrier) :=
  QuasiBorel.Probability.recursiveSelection (keyed.enumeration Carrier.Base.base).encode
    (Space.Countable.encode_injective keyed) keyed.firstOrder.standardBorel output.standardBorel
    Measure.StandardBorel.unit (Hom.constant _ parameter point) (Space.RecursiveMemo.body keyed output source)

theorem toAtomic_pinOverlay (masked : (Space.Types.space (Masked key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier)
    (lower : Measure.Kernel.Masked (key.denote Carrier.Base.base) (result.denote Carrier.Base.base))
    (value : result.denote Carrier.Base.base) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output))
        (pinOverlay keyed output order rank masked at_
          (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower,
            Space.Comparison.ofAtomic output value)) =
      Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_) value
        (Measure.Kernel.Residual.overlay order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_))
          (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked) lower) := by
  show Space.Comparison.toAtomic (.memo keyed (.sum .unit output))
    (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output))
      (Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_)
        (Space.Comparison.toAtomic output (Space.Comparison.ofAtomic output value))
        (Measure.Kernel.Residual.overlay order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_))
          (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked)
          (Space.Comparison.toAtomic (.memo keyed (.sum .unit output))
            (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower))))) = _
  rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic,
    Space.Comparison.toAtomic_ofAtomic]

theorem aboveThen_apply (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
      (SFinite.object codomain))
    (lower : Measure.Kernel.Masked (key.denote Carrier.Base.base) (result.denote Carrier.Base.base))
    (value : result.denote Carrier.Base.base)
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (aboveThen keyed output order rank source point masked at_ kernel
        (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower,
          Space.Comparison.ofAtomic output value)).val set =
      Measure.lintegral
        (Measure.Kernel.Residual.upper order rank (rawKeyed keyed)
          (rawSelection keyed output source point) () (Space.Comparison.toAtomic keyed.firstOrder at_)
          (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked) (lower, value))
        (fun table => (kernel (Space.Comparison.ofAtomic output value,
          Space.Comparison.ofAtomic (.memo keyed output) table)).val set) := by
  unfold aboveThen
  rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable)]
  refine (lintegral_residual_embed keyed output order rank source point
    (pinOverlay keyed output order rank masked at_
      (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower, Space.Comparison.ofAtomic output value))
    (Hom.comp kernel (Space.pairLeft _ _ (Space.Comparison.ofAtomic output value))) measurable).trans ?_
  rw [toAtomic_pinOverlay]
  rfl

theorem drawThen_apply (point : parameter.Carrier) (at_ : (Space.Types.space key).Carrier)
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space (Masked key result)) (Space.Types.space result))
      (SFinite.object codomain))
    (lower : Measure.Kernel.Masked (key.denote Carrier.Base.base) (result.denote Carrier.Base.base))
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set) :
    (drawThen source point at_ kernel
        (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower)).val set =
      Measure.lintegral
        (QuasiBorel.Probability.recursiveBodyKernel (keyed.enumeration Carrier.Base.base).encode
          (Space.Countable.encode_injective keyed) keyed.firstOrder.standardBorel output.standardBorel
          Measure.StandardBorel.unit (Hom.constant _ parameter point)
          (Space.RecursiveMemo.body keyed output source)
          (Space.Comparison.toAtomic keyed.firstOrder at_, lower, ()))
        (fun value => (kernel (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower,
          Space.Comparison.ofAtomic output value)).val set) := by
  unfold drawThen
  rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable)]
  refine Eq.trans ?_ (lintegral_body keyed output source point _ lower
    (Hom.comp kernel (Space.pairLeft _ _ (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) lower)))
    measurable).symm
  rw [Space.Comparison.ofAtomic_toAtomic]
  rfl

/-- At a hidden key, we can draw the value from the body using the table below
that key and then draw the residual above it. -/
theorem bind_split (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier)
    (free : masked at_ = Sum.inl ()) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
      (SFinite.object codomain)) :
    SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)))
        (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _))) =
      SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)))
        (Hom.comp (drawThen source point at_
            (aboveThen keyed output order rank source point masked at_ kernel))
          (lowerAt keyed output order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)))) := by
  refine bind_eq_of_lintegral fun set measurable => ?_
  rw [lintegral_residual_embed keyed output order rank source point masked _ measurable,
    lintegral_residual_embed keyed output order rank source point masked _ measurable]
  have freeRaw : Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked
      (Space.Comparison.toAtomic keyed.firstOrder at_) = Sum.inl () :=
    (toAtomic_masked_apply keyed output masked at_).trans (by rw [free]; rfl)
  refine (Measure.Kernel.Residual.lintegral_residual_split order rank (rawKeyed keyed)
    (rawSelection keyed output source point) () _ _ freeRaw
    (test := fun pair => (kernel (Space.Comparison.ofAtomic output pair.1,
      Space.Comparison.ofAtomic (.memo keyed output) pair.2)).val set)
    (FirstOrder.Values.atomic_measurable (.product output (.memo keyed output))
      (Hom.comp kernel (Space.Comparison.ofAtomic (.product output (.memo keyed output)))) measurable)).trans ?_
  refine Measure.lintegral_congr _ fun table => ?_
  show _ = (drawThen source point at_
      (aboveThen keyed output order rank source point masked at_ kernel)
      (lowerAt keyed output order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_))
        (Space.Comparison.ofAtomic (.memo keyed output) table))).val set
  rw [lowerAt_ofAtomic, drawThen_apply keyed output source point at_ _ _ measurable]
  refine Measure.lintegral_congr _ fun value => ?_
  rw [aboveThen_apply keyed output order rank source point masked at_ kernel _ value measurable]

/-- Suppose two tables agree at and above the rank of a hidden key. When we
fix that key in the masked table, we can read the residual above the key from
the other table. -/
theorem bind_pin (point : parameter.Carrier)
    (masked other pinned : (Space.Types.space (Masked key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier) (value : (Space.Types.space result).Carrier)
    (same : ∀ entry, ¬ order.lt (rank entry) (rank (Space.Comparison.toAtomic keyed.firstOrder at_)) →
      Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) other entry =
        Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked entry)
    (pinnedAt : Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) pinned =
      Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_)
        (Space.Comparison.toAtomic output value)
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) other))
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.Types.space (.arrow key result)) (SFinite.object codomain)) :
    SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, pinned))) kernel =
      SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, other)))
        (Hom.comp (aboveThen keyed output order rank source point masked at_
            (Hom.comp kernel (Space.second _ _)))
          (Space.pair (lowerAt keyed output order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)))
            (Hom.constant _ _ value))) := by
  refine bind_eq_of_lintegral fun set measurable => ?_
  rw [lintegral_residual_embed keyed output order rank source point pinned _ measurable,
    lintegral_residual_embed keyed output order rank source point other _ measurable, pinnedAt]
  refine (Measure.Kernel.Residual.lintegral_residual_pin order rank (rawKeyed keyed)
    (rawSelection keyed output source point) () _ _ _ same _
    (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp kernel (Space.Comparison.ofAtomic (.memo keyed output))) measurable)).trans ?_
  refine Measure.lintegral_congr _ fun table => ?_
  have read := aboveThen_apply keyed output order rank source point masked at_
    (Hom.comp kernel (Space.second _ _))
    (Measure.Kernel.lowerTable order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)) table)
    (Space.Comparison.toAtomic output value) measurable
  rw [Space.Comparison.ofAtomic_toAtomic] at read
  show _ = (aboveThen keyed output order rank source point masked at_ (Hom.comp kernel (Space.second _ _))
    (lowerAt keyed output order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_))
      (Space.Comparison.ofAtomic (.memo keyed output) table), value)).val set
  rw [lowerAt_ofAtomic, read]
  rfl

/-- Suppose the body has the same law for every table consistent with the
masked table. We can draw the hidden value once from that law and keep it
fixed. -/
theorem bind_answered (point : parameter.Carrier)
    (masked : (Space.Types.space (Masked key result)).Carrier) (at_ : (Space.Types.space key).Carrier)
    (free : masked at_ = Sum.inl ())
    (answer : (Space.Monad.laws .prob (Space.Types.space result)).Carrier)
    (answers : ∀ table, Measure.Kernel.Residual.Agrees
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked) table →
      source (at_, Space.Comparison.ofAtomic (.memo keyed (.sum .unit output))
        (Measure.Kernel.lowerTable order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)) table),
        point) = answer)
    (pinned : Hom (Space.Types.space result) (Space.Types.space (Masked key result)))
    (pinnedAt : ∀ value, Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (pinned value) =
      Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_)
        (Space.Comparison.toAtomic output value)
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked))
    {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
      (SFinite.object codomain)) :
    SFinite.bind (Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual keyed output order rank source (point, masked)))
        (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _))) =
      SFinite.bind (Space.Monad.Laws.embed .prob _ answer)
        (SFinite.bindContext
          (Hom.comp (Space.Monad.Laws.embed .prob _)
            (Hom.comp (Space.RecursiveMemo.residual keyed output order rank source)
              (Space.pair (Hom.constant _ _ point) pinned)))
          kernel) := by
  refine bind_eq_of_lintegral fun set measurable => ?_
  rw [lintegral_residual_embed keyed output order rank source point masked _ measurable,
    FirstOrder.Values.lintegral_embed output answer _ measurable]
  have freeRaw : Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked
      (Space.Comparison.toAtomic keyed.firstOrder at_) = Sum.inl () :=
    (toAtomic_masked_apply keyed output masked at_).trans (by rw [free]; rfl)
  have answersRaw : ∀ table, Measure.Kernel.Residual.Agrees
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked) table →
      QuasiBorel.Probability.recursiveBodyKernel (keyed.enumeration Carrier.Base.base).encode
          (Space.Countable.encode_injective keyed) keyed.firstOrder.standardBorel output.standardBorel
          Measure.StandardBorel.unit (Hom.constant _ parameter point)
          (Space.RecursiveMemo.body keyed output source)
          (Space.Comparison.toAtomic keyed.firstOrder at_,
            Measure.Kernel.lowerTable order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)) table, ()) =
        FirstOrder.Values.lawMeasure .prob output answer := fun table agrees => by
    show FirstOrder.Values.lawMeasure .prob output
      (source (Space.Comparison.ofAtomic keyed.firstOrder (Space.Comparison.toAtomic keyed.firstOrder at_),
        Space.Comparison.ofAtomic (.memo keyed (.sum .unit output))
          (Measure.Kernel.lowerTable order rank (rank (Space.Comparison.toAtomic keyed.firstOrder at_)) table),
        point)) = _
    rw [Space.Comparison.ofAtomic_toAtomic, answers table agrees]
  rw [Measure.Kernel.Residual.residual_answered order rank (rawKeyed keyed)
      (rawSelection keyed output source point) () _ _ freeRaw answersRaw]
  refine (Measure.Measure.lintegral_bind _ _ (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _)))
        (Space.Comparison.ofAtomic (.memo keyed output))) measurable)).trans ?_
  refine Measure.lintegral_congr _ fun value => ?_
  rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable)]
  refine Eq.trans ?_ (lintegral_residual_embed keyed output order rank source point
    (pinned (Space.Comparison.ofAtomic output value))
    (Hom.comp kernel (Space.pairLeft _ _ (Space.Comparison.ofAtomic output value))) measurable).symm
  rw [pinnedAt, Space.Comparison.toAtomic_ofAtomic]
  refine Measure.Kernel.Residual.lintegral_residual_congr order rank _ _ ()
    (Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_) value
      (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) masked))
    (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp (Hom.comp kernel (Space.pair (tableAt at_) (Hom.identity _)))
        (Space.Comparison.ofAtomic (.memo keyed output))) measurable)
    (FirstOrder.Values.atomic_measurable (.memo keyed output)
      (Hom.comp (Hom.comp kernel (Space.pairLeft _ _ (Space.Comparison.ofAtomic output value)))
        (Space.Comparison.ofAtomic (.memo keyed output))) measurable) fun table agrees => ?_
  have read : table (Space.Comparison.toAtomic keyed.firstOrder at_) = value :=
    agrees _ _ (Measure.Kernel.Residual.pin_same _ _ _)
  show (kernel (tableAt (result := result) at_ (Space.Comparison.ofAtomic (.memo keyed output) table),
      Space.Comparison.ofAtomic (.memo keyed output) table)).val set =
    (kernel (Space.Comparison.ofAtomic output value, Space.Comparison.ofAtomic (.memo keyed output) table)).val set
  rw [tableAt_ofAtomic keyed output, read]

end RePPL.Ch.Meaning.Memo.Recursive
