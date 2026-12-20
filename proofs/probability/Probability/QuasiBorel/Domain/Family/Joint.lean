module

public import Probability.QuasiBorel.Domain.Family.Assemble
public import Probability.QuasiBorel.Domain.Powerdomain.Laws

/-!
# Joint laws on total spaces

Over the real source, a family of fibre laws `k i ∈ T (A i)` is jointly
admitted when `i ↦ T inᵢ (k i)` is a quasi-Borel morphism out of the index
(`Admitted`). That is a joint condition, assumed rather than derived from the
pointwise laws. An admitted kernel is a
continuous map out of the equality-ordered index (`jointMap`), and a base law
`μ ∈ T I` binds it to the joint law `μ >>= (i ↦ T inᵢ (k i))` on `Σ_I A`
(`jointLaw`, Pro §5.4). Its expectations integrate each fibre law's
expectation of the test restricted to that fibre against `μ`, and its index
marginal is `μ` reweighted by the fibre masses, which is `μ` itself for a
kernel of probability laws. Over a QBS-discrete index every kernel is
admitted.

Over the index `K` of a reindexing `d^* R`, a key-tagged law
`⟨k, μ⟩` injects into laws on the total by `injectLaw`, jointly in the full
key; it is the case analysis on the key's tag of a bind per tag. An assembled
regional kernel of laws, read at a fixed context whose every key lies in the
region, is admitted (`assembleRegional_admitted`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe v w x r c q

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain
open Probability.QuasiBorel.Domain.Powerdomain (functional)

namespace PredomainFamily

variable {I : Space.{0, w} realSource}

/-- A kernel of fibre laws is jointly admitted when its injections into the
total space vary as a quasi-Borel morphism of the index. -/
@[expose] def Admitted (A : PredomainFamily.{0, v, w} I)
    (kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier) : Prop :=
  ∀ ⦃index : Probability.Measure.Real.Carrier → I.Carrier⦄, I.Random index →
    (powerdomain A.total).space.Random
      (fun seed => Powerdomain.map (A.fibreMk (index seed)) (kernel (index seed)))

/-- An admitted kernel, as a continuous map out of the equality-ordered index. -/
@[expose] noncomputable def jointMap (A : PredomainFamily.{0, v, w} I)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) : Hom (Predomain.discrete I) (powerdomain A.total) :=
  ⟨{ toFun := fun index => Powerdomain.map (A.fibreMk index) (kernel index)
     map_random := fun accepted => admitted accepted },
   CPO.continuous_from_discrete _ _⟩

/-- The joint law `μ >>= (i ↦ T inᵢ (k i))` of a base law and an admitted kernel. -/
@[expose] noncomputable def jointLaw (A : PredomainFamily.{0, v, w} I)
    (base : (powerdomain (Predomain.discrete I)).space.Carrier)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) : (powerdomain A.total).space.Carrier :=
  Powerdomain.bind (Predomain.discrete I) A.total (base, A.jointMap admitted)

/-- The index marginal of an admitted kernel: the point mass at each index,
scaled by that fibre law's mass. -/
@[expose] noncomputable def marginalKernel (A : PredomainFamily.{0, v, w} I)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) :
    Hom (Predomain.discrete I) (powerdomain (Predomain.discrete I)) :=
  Hom.comp (Powerdomain.scale (Predomain.discrete I))
    (pair (Hom.comp (Powerdomain.mass A.total) (A.jointMap admitted))
      (Powerdomain.pure (Predomain.discrete I)))

/-- Expectations of the joint law: integrate, against the base law, each fibre
law's expectation of the test restricted to that fibre. -/
theorem functional_jointLaw (A : PredomainFamily.{0, v, w} I)
    (base : (powerdomain (Predomain.discrete I)).space.Carrier)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) (test : Hom A.total weight) :
    functional (A.jointLaw base admitted) test =
        functional base (Powerdomain.throughTest (A.jointMap admitted) test) ∧
      ∀ index, Powerdomain.throughTest (A.jointMap admitted) test index =
        functional (kernel index) (Hom.comp test (A.fibreMk index)) :=
  ⟨Powerdomain.functional_bind base (A.jointMap admitted) test,
    fun index => Powerdomain.functional_map (A.fibreMk index) (kernel index) test⟩

/-- The marginal kernel at an index is the point mass there scaled by the
fibre law's mass. -/
theorem marginalKernel_apply (A : PredomainFamily.{0, v, w} I)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) (index : I.Carrier) :
    A.marginalKernel admitted index =
      Powerdomain.scale (Predomain.discrete I)
        (Powerdomain.mass (A.fibre index) (kernel index),
          Powerdomain.pure (Predomain.discrete I) index) := by
  show Powerdomain.scale (Predomain.discrete I)
      (Powerdomain.mass A.total (Powerdomain.map (A.fibreMk index) (kernel index)),
        Powerdomain.pure (Predomain.discrete I) index) = _
  rw [Powerdomain.mass_map]

/-- The index marginal of the joint law is the base law bound to the marginal
kernel. -/
theorem map_project_jointLaw (A : PredomainFamily.{0, v, w} I)
    (base : (powerdomain (Predomain.discrete I)).space.Carrier)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel) :
    Powerdomain.map A.project (A.jointLaw base admitted) =
      Powerdomain.bind (Predomain.discrete I) (Predomain.discrete I)
        (base, A.marginalKernel admitted) := by
  apply Powerdomain.ext
  intro (test : Hom (Predomain.discrete I) weight)
  refine ((Powerdomain.functional_map A.project _ test).trans
    (A.functional_jointLaw base admitted _).1).trans ?_
  refine Eq.trans ?_ (Powerdomain.functional_bind base (A.marginalKernel admitted) test).symm
  congr 1
  apply Hom.ext
  intro (index : I.Carrier)
  refine ((A.functional_jointLaw base admitted _).2 index).trans ?_
  show _ = functional (A.marginalKernel admitted index) test
  have restricted : Hom.comp (Hom.comp test A.project) (A.fibreMk index) =
      Hom.constant (A.fibre index) weight (test index) :=
    Hom.ext fun _ => rfl
  have marginal : functional (A.marginalKernel admitted index) test =
      ENNReal.mul (Powerdomain.mass (A.fibre index) (kernel index)) (test index) :=
    congrArg (fun law => functional law test) (A.marginalKernel_apply admitted index)
  have constant : functional (kernel index) (Hom.constant (A.fibre index) weight (test index)) =
      ENNReal.mul (Powerdomain.mass (A.fibre index) (kernel index)) (test index) :=
    (Powerdomain.functional_constant (kernel index) (test index)).trans (ENNReal.mul_comm _ _)
  exact ((congrArg (fun current => functional (kernel index) current) restricted).trans
    constant).trans marginal.symm

/-- For a kernel of probability laws the index marginal is the base law. -/
theorem map_project_jointLaw_of_mass_one (A : PredomainFamily.{0, v, w} I)
    (base : (powerdomain (Predomain.discrete I)).space.Carrier)
    {kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier}
    (admitted : A.Admitted kernel)
    (probability : ∀ index, Powerdomain.mass (A.fibre index) (kernel index) = ENNReal.one) :
    Powerdomain.map A.project (A.jointLaw base admitted) = base := by
  rw [A.map_project_jointLaw base admitted]
  apply Powerdomain.ext
  intro (test : Hom (Predomain.discrete I) weight)
  refine (Powerdomain.functional_bind base (A.marginalKernel admitted) test).trans ?_
  congr 1
  apply Hom.ext
  intro (index : I.Carrier)
  show functional (A.marginalKernel admitted index) test = test index
  have marginal : functional (A.marginalKernel admitted index) test =
      ENNReal.mul (Powerdomain.mass (A.fibre index) (kernel index)) (test index) :=
    congrArg (fun law => functional law test) (A.marginalKernel_apply admitted index)
  rw [marginal, probability]
  exact ENNReal.one_mul _

/-- Over a QBS-discrete index every kernel of fibre laws is admitted: a tag plot
is assembled from constants, and the injected laws follow it. -/
theorem admitted_of_tags {ι : Type w}
    (A : PredomainFamily.{0, v, w} (Space.tags realSource ι))
    (kernel : ∀ index, (powerdomain (A.fibre index)).space.Carrier) : A.Admitted kernel := by
  have general : ∀ {random : Probability.Measure.Real.Carrier →
      Σ _ : ι, (Space.terminal realSource).Carrier},
      SigmaRandom (fun _ : ι => Space.terminal realSource) random →
        (powerdomain A.total).space.Random (fun seed =>
          Powerdomain.map (A.fibreMk (random seed).1) (kernel (random seed).1)) := by
    intro random generated
    induction generated with
    | mk tag _ =>
        exact (powerdomain A.total).space.constant
          (Powerdomain.map (A.fibreMk tag) (kernel tag))
    | reparam measurable _ previous => exact (powerdomain A.total).space.reparam measurable previous
    | piecewise partition _ previous =>
        exact (powerdomain A.total).space.piecewise partition previous
  intro index accepted
  exact general (random := fun seed => ⟨index seed, ()⟩) accepted

section Inject

variable {ι : Type w} {K : Space.{0, x} realSource} (d : QuasiBorel.Hom K (Space.tags realSource ι))

/-- The real source has a seed. -/
private theorem realInhabited : Nonempty Probability.Measure.Real.Carrier :=
  ⟨Probability.Real.Construction.Dedekind.zero⟩

/-- A payload carried along an equation of tags is the same dependent pair. -/
private theorem sigma_transport (R : ι → Predomain.{0, r} realSource) {index : ι} (key : K.Carrier)
    (tag : d key = index) (value : (R index).space.Carrier) :
    (⟨d key, reindexExternalFibreMap d R key (Predomain.transport R tag.symm value)⟩ :
      Σ index, (R index).space.Carrier) = ⟨index, value⟩ := by
  refine Eq.trans (congrArg (Sigma.mk (d key)) (reindexExternalFibreMap_apply d R key _)) ?_
  subst tag
  exact congrArg (Sigma.mk _) (congrArg (fun f : Hom _ _ => f value) (transport_rfl R (d key)))

/-- The injections of tag `index`'s keys into laws on the total, as one map
into the exponential. Along a random key plot and a random payload plot, the
injected points lie over tag `index`, where the sum accepts them. -/
private noncomputable def keyInjections (R : ι → Predomain.{0, r} realSource) (index : ι) :
    Hom (discrete (K.subtype fun key => d key = index))
      (exponential (R index) (powerdomain ((ofExternal R).reindex d).total)) :=
  discreteMap
    { toFun := fun key => Hom.comp (Powerdomain.pure _)
        (Hom.comp (((ofExternal R).reindex d).fibreMk key.val)
          (Hom.comp (reindexExternalFibreMap d R key.val) (Predomain.transport R key.property.symm)))
      map_random := fun {keys} accepted {randomPair} pairRandom =>
        (Powerdomain.pure _).val.map_random
          ⟨K.reparam pairRandom.1 accepted,
           cast (congrArg (SigmaRandom fun index => (R index).space) (funext fun seed =>
             (sigma_transport d R _ (keys (randomPair seed).1).property (randomPair seed).2).symm))
             (SigmaRandom.mk index pairRandom.2)⟩ }

/-- At a key's own tag, the injection is `T(inₖ)`: the transport is the
identity. -/
private theorem keyInjections_self (R : ι → Predomain.{0, r} realSource) (key : K.Carrier) :
    keyInjections d R (d key) ⟨key, rfl⟩ =
      Hom.comp (Powerdomain.pure _)
        (Hom.comp (((ofExternal R).reindex d).fibreMk key) (reindexExternalFibreMap d R key)) :=
  Hom.ext fun value => congrArg (fun point => Powerdomain.pure _
      (((ofExternal R).reindex d).fibreMk key (reindexExternalFibreMap d R key point)))
    (congrArg (fun f : Hom _ _ => f value) (transport_rfl R (d key)))

/-- The key of a point of tag `index`, as a key of that tag. -/
private def keyRead (P : ι → Predomain.{0, r} realSource) (index : ι) :
    Regional.{0, max x r, x, max x r}
      (fun point : ((ofExternal P).reindex d).total.space.Carrier => d point.1 = index ∧ True)
      (discrete (K.subtype fun key => d key = index)) :=
  ⟨fun point => ⟨point.val.1, point.property.1⟩, fun {_} probe =>
    ⟨fun {plot} accepted => cast (congrArg K.Random (funext fun seed =>
        (congrArg Sigma.fst (probe.at_val (plot seed))).symm)) (probe.map.val.map_random accepted).1,
     (CPO.continuous_to_discrete_iff _ _).mpr fun first second below => Subtype.ext (by
       show (probe.at_ first).val.1 = (probe.at_ second).val.1
       rw [probe.at_val, probe.at_val]
       exact (probe.map.property.monotone below).tag)⟩⟩

/-- The law of tag `index`, bound to the injections of its key. -/
private noncomputable def injectAt (R : ι → Predomain.{0, r} realSource) (index : ι) :
    Regional.{0, max x r, max x r, max x r}
      (fun point : ((ofExternal (fun index => powerdomain (R index))).reindex d).total.space.Carrier =>
        d point.1 = index ∧ True)
      (powerdomain ((ofExternal R).reindex d).total) :=
  Regional.postcomp
    (Hom.comp (Powerdomain.bind (R index) ((ofExternal R).reindex d).total)
      (pair (second _ _) (Hom.comp (keyInjections d R index) (first _ _))))
    (Regional.pair (keyRead d (fun index => powerdomain (R index)) index)
      (Regional.precomp (tagProject realInhabited (fun index => powerdomain (R index)) index)
        (Regional.ofHom _ (reindexTotal d (ofExternal fun index => powerdomain (R index))))
        (fun point => by rw [Regional.ofHom_value]; exact point.property.1)))

/-- `⟨k, μ⟩ ↦ T(inₖ) μ`, jointly in the full key: the case analysis on the
key's tag of the per-tag binds. -/
noncomputable def injectLaw (R : ι → Predomain.{0, r} realSource) :
    Hom ((ofExternal (fun index => powerdomain (R index))).reindex d).total
      (powerdomain ((ofExternal R).reindex d).total) :=
  Regional.toHom (regionalCase
    (fun point : ((ofExternal (fun index => powerdomain (R index))).reindex d).total.space.Carrier =>
      d point.1) (fun _ _ => True)
    (Keyed.tag d (Keyed.ofHom _ ((ofExternal fun index => powerdomain (R index)).reindex d).project))
    (injectAt d R))

theorem injectLaw_apply (R : ι → Predomain.{0, r} realSource) (key : K.Carrier)
    (law : (powerdomain (R (d key))).space.Carrier) :
    injectLaw d R ⟨key, law⟩ =
      Powerdomain.map (Hom.comp (((ofExternal R).reindex d).fibreMk key)
        (reindexExternalFibreMap d R key)) law := by
  unfold injectLaw
  refine Eq.trans (Regional.toHom_apply _ _) ?_
  refine Eq.trans (regionalCase_value (keyed := Keyed.tag d
    (Keyed.ofHom _ ((ofExternal fun index => powerdomain (R index)).reindex d).project)) _ _ _ _ _) ?_
  unfold injectAt
  refine Eq.trans (Regional.postcomp_value _ _ _) ?_
  refine Eq.trans (congrArg _ (Regional.pair_value _ _ _)) ?_
  refine Eq.trans (congrArg _ (Prod.ext (y := (_, law)) rfl
    ((Regional.precomp_value _ _ _ _).trans
      ((congrArg (fun value =>
          (tagProject realInhabited (fun index => powerdomain (R index)) (d key)).value value)
        (Subtype.ext (Regional.ofHom_value _ _ _))).trans
        (tagProject_value realInhabited (fun index => powerdomain (R index)) (d key)
          ⟨⟨d key, law⟩, rfl⟩))))) ?_
  refine Eq.trans (congrArg (fun f => Powerdomain.bind (R (d key)) ((ofExternal R).reindex d).total
    (law, f)) (keyInjections_self d R key)) ?_
  rfl

/-- Admission, derived. At a fixed context whose every key lies in the region,
the assembled kernel of laws is admitted. The assembly is read along the probe
`k ↦ (context, k)` out of `discrete K`, widened to the probe level by the
nullary unit, and composed with `injectLaw`. -/
theorem assembleRegional_admitted {C : Predomain.{0, c} realSource}
    {R : ι → Predomain.{0, r} realSource} (S : ι → Region (product C (discrete K)))
    (run : ∀ index, Regional.{0, max c x, r, max x q}
      (fun point => d (Prod.snd point) = index ∧ S index point) (powerdomain (R index)))
    (context : C.space.Carrier) (inside : ∀ key, S (d key) (context, key)) :
    ((ofExternal R).reindex d).Admitted (fun key =>
      Powerdomain.map (reindexExternalFibreMap d R key)
        ((run (d key)).value ⟨(context, key), rfl, inside key⟩)) := by
  intro keys accepted
  let unit : Predomain.{0, max x q} realSource :=
    Predomain.pi (fun index : PEmpty.{max x q + 1} => PEmpty.elim index)
  let probe : Probe (fun point => S (d ((second C (discrete K)).val.toFun point)) point)
      (product (discrete K) unit) :=
    ⟨pair (Hom.constant _ C context) (first _ _), fun point => inside point.1⟩
  let assembly := assembleRegional d (second C (discrete K)).val.toFun S
    (Keyed.ofHom _ (second C (discrete K))) run
  have read := (Hom.comp (injectLaw d R) (assembly.read probe)).val.map_random
    (random := fun seed => (keys seed, fun index => index.elim))
    ⟨accepted, unit.space.constant (fun index => index.elim)⟩
  refine cast (congrArg (powerdomain ((ofExternal R).reindex d).total).space.Random
    (funext fun seed => ?_)) read
  show injectLaw d R (assembly.read probe (keys seed, fun index => index.elim)) = _
  refine Eq.trans (congrArg (injectLaw d R) (Regional.read_apply assembly probe _)) ?_
  have located : probe.at_ (keys seed, fun index => index.elim) =
      ⟨(context, keys seed), inside (keys seed)⟩ :=
    Subtype.ext ((Probe.at_val probe (keys seed, fun index => index.elim)).trans rfl)
  refine Eq.trans (congrArg (fun point => injectLaw d R (assembly.value point)) located) ?_
  refine Eq.trans (congrArg (injectLaw d R) (assembleRegional_value _ _ _ _ _ _ _)) ?_
  refine Eq.trans (injectLaw_apply d R _ _) ?_
  exact congrArg (fun morphism : Hom _ _ => morphism _)
    (Powerdomain.map_comp (reindexExternalFibreMap d R (keys seed))
      (((ofExternal R).reindex d).fibreMk (keys seed)))

end Inject

end PredomainFamily

end

end Probability.QuasiBorel.Domain
