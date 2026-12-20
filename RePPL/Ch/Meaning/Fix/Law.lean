module

public import RePPL.Ch.Meaning.Safe.Promote
meta import Trust.Claim

/-!
# The least law of `fix`

`fix init body` means the least law of its body's positive reading on an
invariant, read at the initial point (`Safe.lean`, the `.fix` arm). This
module names that reading as an operator on approximants over the invariant's
points (`fixOperator`) and states the meaning through it on any invariant the
rule accepts, whichever one the derivation chose (`fix_get`).

The least law is the supremum of the zero-based unfoldings at each measurable
set (`fix_apply`) and under each nonnegative test (`fix_lintegral`). It is a
fixed point of the operator (`fix_unfold`) and lies below every family one
step keeps below itself (`fix_le_of_prefixed`). `promote (fix init body)` is
safe where the unfoldings reach mass one at every initial point
(`fix_promote_safe`).

A first-order `fix` reads the same way on the first-order carriers
(`FirstOrderInterpretation.kernel_fix_apply`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Law

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}

/-- A `fix` body has a positive reading on an invariant. -/
abbrev FixReads
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (invariant : Safe.Invariant state context) : Prop :=
  (Safe.fixChild (Safe.FixScope.root state result context) body (Safe.denoteOn body invariant.body)
    (Safe.fixRead body (Safe.FixScope.root state result context) invariant invariant.body)).Dom

/-- A `fix` body's positive reading on an invariant, as an operator on
approximants over the invariant's points: each point enters the body with its
state and outer environment. -/
@[trust_claim] noncomputable def fixOperator
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (invariant : Safe.Invariant state context) (reads : FixReads body invariant) :
    SFinite.PositiveMap invariant.space (Space.Types.space result) invariant.space
      (Space.Types.space result) :=
  ((Safe.fixChild (Safe.FixScope.root state result context) body (Safe.denoteOn body invariant.body)
        (Safe.fixRead body (Safe.FixScope.root state result context) invariant invariant.body)).get
      reads).precomp
    invariant.entry

/-- The point of an invariant at which a `fix` starts from an environment of a
region: the initial state with the environment. -/
@[reducible] noncomputable def fixStart {init : Syntax.Core.Phrase context (.val state)}
    {region : Safe.Region context} {invariant : Safe.Invariant state context}
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (point : region.space.Carrier) : invariant.space.Carrier :=
  ⟨((Safe.denoteOn init region).get initSafe point, point.val), root point⟩

variable {init : Syntax.Core.Phrase context (.val state)}
  {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
    (.code .sfin result)}

/-- FIX. A `fix` is safe on a region when its initial state is, and its body
reads on an invariant measurable over the region that holds every initial
point.

`region` is the set of allowed outer environments. `invariant` is a set of
state/environment pairs that is measurable relative to those environments.
`root` puts every initial pair in that set. `reads` supplies a positive
operator describing how one body step uses an approximating family of
recursive-call laws. These premises construct the semantic safety evidence
for the least-law interpretation, without a termination or mass-one premise. -/
@[trust_claim] theorem fix_safe {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context) (measurable : invariant.MeasurableOver region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant) : Safe (.fix init body) region :=
  Safe.fixOn initSafe ⟨invariant, measurable, root, reads⟩

/-- A `fix` means the least law of its body's operator on any invariant the
rule accepts, read at the initial point. -/
@[trust_claim] theorem fix_get {region : Safe.Region context} (safe : Safe (.fix init body) region)
    (invariant : Safe.Invariant state context) (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant) (point : region.space.Carrier) :
    Safe.meaningOn (.fix init body) region safe point =
      SFinite.least (fixOperator body invariant reads) (fixStart initSafe root point) :=
  (congrArg (fun reading => reading point) (Safe.meaningOn_eq_get _ region safe)).trans
    (Safe.fix_get_eq_with init body safe invariant initSafe root reads point)

/-- On each measurable set, a `fix` means the supremum of its zero-based
unfoldings at the initial point, on any invariant the rule accepts.

Here `region` is the set of allowed outer environments, and `invariant` is a
set of state/environment pairs. `initSafe` gives the initial state's meaning,
`root` puts each initial pair in the invariant, and `reads` supplies the body's
positive operator on families of s-finite laws over that invariant. The `safe`
premise gives the recursive program a meaning on `region`.

`unroll` starts with the zero law and applies this operator `count` times.
The equality concerns the mass of the measurable output set `set` at the
chosen input `point`. `iSup` is the supremum in the extended nonnegative reals,
so the total mass need not be finite or one. -/
@[trust_claim] theorem fix_apply {region : Safe.Region context}
    (safe : Safe (.fix init body) region) (invariant : Safe.Invariant state context)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant) (point : region.space.Carrier)
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    (Safe.meaningOn (.fix init body) region safe point).val set =
      Real.ENNReal.iSup (fun count =>
        (SFinite.unroll (fixOperator body invariant reads) count (fixStart initSafe root point)).val
          set) := by
  rw [fix_get safe invariant initSafe root reads point]
  exact SFinite.least_apply _ _ @measurable

/-- Every nonnegative test integrates against a `fix` to the supremum of its
integrals against the zero-based unfoldings.

Here `region` is the set of allowed outer environments, and `invariant` is a
set of state/environment pairs. `initSafe` gives the initial state's meaning,
`root` puts each initial pair in the invariant, and `reads` supplies the body's
positive operator on families of s-finite laws over that invariant. The `safe`
premise gives the recursive program a meaning on `region`.

`unroll` starts with the zero law and iterates the body operator. `lintegral`
is the library's nonnegative integral, and `test` takes values in the extended
nonnegative reals. The statement uses that integral for an arbitrary such
test function and does not add a measurability premise for the test. -/
@[trust_claim] theorem fix_lintegral {region : Safe.Region context}
    (safe : Safe (.fix init body) region) (invariant : Safe.Invariant state context)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant) (point : region.space.Carrier)
    (test : (Space.Types.space result).Carrier → Real.ENNReal) :
    Measure.lintegral (Safe.meaningOn (.fix init body) region safe point).val test =
      Real.ENNReal.iSup (fun count =>
        Measure.lintegral
          (SFinite.unroll (fixOperator body invariant reads) count
            (fixStart initSafe root point)).val
          test) := by
  rw [fix_get safe invariant initSafe root reads point]
  exact SFinite.least_lintegral _ _ test

/-- A `fix` means one step of its body's operator applied to its least law.

Here `region` is the set of allowed outer environments, and `invariant` is a
set of state/environment pairs. `initSafe` gives the initial state's meaning,
`root` puts each initial pair in the invariant, and `reads` supplies the body's
positive operator on families of s-finite laws over that invariant. The `safe`
premise gives the recursive program a meaning on `region`.

`SFinite.least` is the least family obtained from zero-based unfoldings.
`fixStart` pairs the initial state's value with the outer environment. The
equality evaluates one further body step at that pair. -/
@[trust_claim] theorem fix_unfold {region : Safe.Region context}
    (safe : Safe (.fix init body) region) (invariant : Safe.Invariant state context)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant) (point : region.space.Carrier) :
    Safe.meaningOn (.fix init body) region safe point =
      (fixOperator body invariant reads).operator (SFinite.least (fixOperator body invariant reads))
        (fixStart initSafe root point) := by
  rw [fix_get safe invariant initSafe root reads point, SFinite.least_unfold]

/-- A `fix` lies below every family that one step of its body's operator keeps
below itself, read at the initial point.

Here `region` is the set of allowed outer environments, and `invariant` is a
set of state/environment pairs. `initSafe` gives the initial state's meaning,
`root` puts each initial pair in the invariant, and `reads` supplies the body's
positive operator on families of s-finite laws over that invariant. The `safe`
premise gives the recursive program a meaning on `region`.

`bound` is a measurable family of candidate upper laws. `prefixed` says one
body step applied to `bound` is below `bound` on every measurable output set.
The conclusion compares the masses of the chosen measurable `set` at the
initial pair. It is a leastness result in the pointwise measure order. -/
@[trust_claim] theorem fix_le_of_prefixed {region : Safe.Region context}
    (safe : Safe (.fix init body) region) (invariant : Safe.Invariant state context)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant)
    (bound : SFinite.FamilyHom invariant.space (Space.Types.space result))
    (prefixed : SFinite.Below ((fixOperator body invariant reads).operator bound) bound)
    (point : region.space.Carrier) {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    Real.ENNReal.le ((Safe.meaningOn (.fix init body) region safe point).val set)
      ((bound (fixStart initSafe root point)).val set) := by
  rw [fix_get safe invariant initSafe root reads point]
  exact SFinite.least_least _ bound prefixed _ set @measurable

/-- PROMOTE-FIX. `promote (fix init body)` is safe on a region where `fix` is
and its zero-based unfoldings reach mass one at every initial point. -/
@[trust_claim] theorem fix_promote_safe {region : Safe.Region context}
    (safe : Safe (.fix init body) region) (invariant : Safe.Invariant state context)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : FixReads body invariant)
    (mass : ∀ point,
      Real.ENNReal.iSup (fun count =>
          (SFinite.unroll (fixOperator body invariant reads) count
              (fixStart initSafe root point)).val
            Measure.Set.univ) = Real.ENNReal.one) :
    Safe (Syntax.Core.Code.promote (.fix init body)) region := Safe.promoteOn safe fun point => by
  rw [fix_get safe invariant initSafe root reads point]
  exact (SFinite.least_probability_iff _ _).2 (mass point)

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {σ τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ} {init : Syntax.Core.Phrase Γ (.val σ)}
  {body : Syntax.Core.Phrase (σ :: .arrow σ (.thunk .sfin τ) :: Γ) (.code .sfin τ)}

/-- A first-order `fix`'s kernel at each measurable set is the supremum of its
body operator's zero-based unfoldings at the initial point, read on the
first-order carriers, on any invariant the rule accepts. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_apply
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (invariant : Safe.Invariant σ Γ) (initSafe : Safe init Measure.Set.univ)
    (root : ∀ point,
      invariant ((Safe.denoteOn init Measure.Set.univ).get initSafe point, point.val))
    (reads : FixReads body invariant) (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    {region : Measure.Set (τ.denote Carrier.Base.base)} (measurable : o.space.Measurable region) :
    i.kernel ρ region =
      Real.ENNReal.iSup (fun count =>
        FirstOrder.Values.lawMeasure .sfin o
          (SFinite.unroll (fixOperator body invariant reads) count
            (fixStart initSafe root
              (Safe.Region.everywhere Γ (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))))
          region) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Safe.Meaning.meaning_apply]
  refine (Measure.Measure.map_apply _ _ _ measurable).trans ?_
  refine (fix_apply i.safe invariant initSafe root reads _
      (FirstOrder.Values.toAtomic_measurable o measurable)).trans
    ?_
  congr 1
  funext count
  rw [FirstOrder.Values.lawMeasure_eq]
  exact (Measure.Measure.map_apply _ _ _ measurable).symm

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Fix.Law
