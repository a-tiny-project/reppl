module

public import Probability.QuasiBorel.Domain.Family
public import Probability.QuasiBorel.Domain.Regional
public import Probability.QuasiBorel.Measurable.Tags

/-!
# Regional assembly over a key's tags

A key on a context picks, at each point, a key in a quasi-Borel space `K`, and
a quasi-Borel morphism `d : K → tags ι` sends each key to its tag. Given, for
each tag `i`, a region `S i` and a regional reading into `R i` on the part of
`S i` whose key has tag `i`, `assembleRegional` reads every point of the region
`e ↦ S (d (key e)) e` into the total of the reindexed family `d^* R`, keeping
the full key. The region asks, at each point, only for the region of that
point's own tag.

The key need not be a morphism on the whole context. It is enough that its
composite with every probe of the assembled region is a morphism into
`discrete K` (`Keyed`); a global `Hom D (discrete K)` is the instance
`Keyed.ofHom`. Constancy of the tag alone would not do, since the total keeps
the key.

The construction holds over every measurable source, for any index type, with
independent carrier levels. It needs no inhabitant: over an empty source every
plot lands, vacuously, in the tag that a tag plot's enumeration names at zero,
and that tag's reading accepts it. The non-dependent instance `regionalCase`
cases on a tag into one predomain.

Reading a point of a fixed tag of an external family's total (`tagProject`)
does need an inhabited source, as `ofExternal_fibre_random_iff` does, and so do
its consumer `externalSectionsPair` and the inverse of `reindexExternalFibre`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe u a v w x r y q

open Probability.Domain
open Predomain

namespace PredomainFamily

variable {Ω : Type u}

/-! ### Reading one tag -/

/-- The points of an external family's total whose tag is `i`: the preimage
of the tag `i` under the projection. -/
private def tagRefinement {source : Source Ω} {ι : Type w} (E : ι → Predomain.{u, v} source)
    (i : ι) : Refinement (ofExternal E).total :=
  Refinement.preimage (ofExternal E).project
    (Refinement.ofDiscrete (Space.tags source ι) (fun tag => tag = i))

private theorem tagRefinement_holds {source : Source Ω} {ι : Type w}
    (E : ι → Predomain.{u, v} source) (i : ι) (point : (ofExternal E).total.space.Carrier) :
    (tagRefinement E i).holds point ↔ point.1 = i :=
  (Refinement.preimage_holds _ _ point).trans (Refinement.ofDiscrete_holds _ _ _)

/-- A payload carried to a tag, read off an equation of points. -/
private theorem cast_of_eq {ι : Type w} {α : ι → Type v} {point : Σ index, α index} {i : ι}
    {value : α i} (tag : point.1 = i) (equal : point = ⟨i, value⟩) :
    cast (congrArg α tag) point.2 = value := by
  subst equal
  rfl

/-- The payload of a point of tag `i`, in `E i`. Its plots are fibre plots at
`i` (`random_transport`), which are plots of `E i` over an inhabited source
(`ofExternal_fibre_random_iff`). -/
private def tagRead {source : Source Ω} (inhabited : Nonempty Ω) {ι : Type w}
    (E : ι → Predomain.{u, v} source) (i : ι) :
    Hom (Refine (ofExternal E).total (tagRefinement E i)) (E i) :=
  ⟨{ toFun := fun point =>
       cast (congrArg (fun index => (E index).space.Carrier)
         ((tagRefinement_holds E i _).mp point.property)) point.val.2
     map_random := fun {family} accepted =>
       (ofExternal_fibre_random_iff E inhabited i _).mp
         (random_transport (ofExternal E) (index := fun seed => (family seed).val.1)
           (values := fun seed => (family seed).val.2) accepted
           fun seed => (tagRefinement_holds E i _).mp (family seed).property) },
   { monotone := fun {first second} below =>
       (CPO.sigmaLe_transport (fun index => (E index).order)
         ((tagRefinement_holds E i _).mp first.property)
         ((tagRefinement_holds E i _).mp second.property)).mp below
     preserves := fun chain increasing =>
       cast_of_eq ((tagRefinement_holds E i _).mp
           ((Refine (ofExternal E).total (tagRefinement E i)).order.sup chain increasing).property)
         (CPO.sigma_sup_eq (fun index => (E index).order) (fun n => (chain n).val)
         increasing i (fun n => (tagRefinement_holds E i _).mp (chain n).property)
         (fun first second le => (CPO.sigmaLe_transport _
           ((tagRefinement_holds E i _).mp (chain first).property)
           ((tagRefinement_holds E i _).mp (chain second).property)).mp (increasing first second le))) }⟩

/-- A point of tag `i` of an external family's total, read as a value of `E i`
on the region where its tag is `i`. It needs an inhabited source: over the
empty source, the tag-`true` generator accepts the empty plot at tag `false`,
whose fibre may accept no plot (`ofExternal_fibre_random_needs_inhabitant`). A
reindexed total is read by precomposing along `Regional.ofHom _ (reindexTotal d _)`. -/
noncomputable def tagProject {source : Source Ω} (inhabited : Nonempty Ω) {ι : Type w}
    (E : ι → Predomain.{u, v} source) (i : ι) :
    Regional.{u, max w v, v, q} (fun point : (ofExternal E).total.space.Carrier => point.1 = i)
      (E i) :=
  Regional.restrict (fun point inside => (tagRefinement_holds E i point).mpr inside)
    (Regional.ofRefine (tagRefinement E i) (tagRead inhabited E i))

theorem tagProject_value {source : Source Ω} (inhabited : Nonempty Ω) {ι : Type w}
    (E : ι → Predomain.{u, v} source) (i : ι)
    (point : {point : (ofExternal E).total.space.Carrier // point.1 = i}) :
    (tagProject.{u, v, w, q} inhabited E i).value point =
      cast (congrArg (fun index => (E index).space.Carrier) point.property) point.val.2 :=
  (Regional.restrict_value _ _ _).trans ((Regional.ofRefine_value _ _ _).trans rfl)

/-! ### Keys along probes -/

/-- A key map whose composite with every probe of a region, at the probe level
`q`, is a continuous morphism into `discrete K` (`IsHom`): it sends random
probe points to random keys and is constant along their chains. -/
def Keyed {source : Source Ω} {D : Predomain.{u, a} source} {K : Space.{u, x} source}
    (S : Region D) (key : D.space.Carrier → K.Carrier) : Prop :=
  ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
    IsHom E (discrete K) (fun point => key (probe.map point))

/-- `Keyed` is its quantified `IsHom` condition. -/
theorem keyed_iff {source : Source Ω} {D : Predomain.{u, a} source} {K : Space.{u, x} source}
    (S : Region D) (key : D.space.Carrier → K.Carrier) :
    Keyed.{u, a, x, q} S key ↔ ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
      IsHom E (discrete K) (fun point => key (probe.map point)) :=
  Iff.rfl

/-- A global key is keyed along every region. -/
theorem Keyed.ofHom {source : Source Ω} {D : Predomain.{u, a} source} {K : Space.{u, x} source}
    (S : Region D) (key : Hom D (discrete K)) : Keyed.{u, a, x, q} S key :=
  fun probe => Hom.isHom (Hom.comp key probe.map)

/-- A keyed premise is preserved under a tag map `d`: between equality
orders, `d` is continuous. Composition with `d` alone does not make an
arbitrary key keyed. -/
theorem Keyed.tag {source : Source Ω} {D : Predomain.{u, a} source} {K : Space.{u, x} source}
    {ι : Type w} (d : QuasiBorel.Hom K (Space.tags source ι)) {S : Region D}
    {key : D.space.Carrier → K.Carrier} (keyed : Keyed.{u, a, x, q} S key) :
    Keyed.{u, a, w, q} S (fun point => d (key point)) :=
  fun probe => Hom.isHom (Hom.comp (discreteMap (B := discrete (Space.tags source ι)) d)
    (keyed probe).hom)

/-! ### Assembly -/

section Assembly

variable {space : Probability.Measure.Space Ω}
  {D : Predomain.{u, a} (Source.ofMeasurable space)} {K : Space.{u, x} (Source.ofMeasurable space)}
  {ι : Type w} (d : QuasiBorel.Hom K (Space.tags (Source.ofMeasurable space) ι))
  {R : ι → Predomain.{u, r} (Source.ofMeasurable space)}

/-- The assembled value at one point: its key, and its own tag's reading. -/
private def assembled (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    (point : {point // S (d (key point)) point}) :
    ((ofExternal R).reindex d).total.space.Carrier :=
  ⟨key point.val, (run (d (key point.val))).value ⟨point.val, rfl, point.property⟩⟩

/-- At a point of tag `index`, the dependent payload is `run index`'s value. -/
private theorem run_tag (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    (point : D.space.Carrier) (index : ι) (tag : d (key point) = index) (inside : S index point)
    (inside' : S (d (key point)) point) :
    (⟨d (key point), (run (d (key point))).value ⟨point, rfl, inside'⟩⟩ :
        Σ index, (R index).space.Carrier) =
      ⟨index, (run index).value ⟨point, tag, inside⟩⟩ := by
  subst tag
  rfl

/-- At a point of key `k`, the assembled value lies over `k`. -/
private theorem run_key (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    (point : D.space.Carrier) (k : K.Carrier) (same : key point = k) (inside : S (d k) point)
    (inside' : S (d (key point)) point) :
    assembled d key S run ⟨point, inside'⟩ =
      ⟨k, (run (d k)).value ⟨point, congrArg d same, inside⟩⟩ := by
  subst same
  rfl

open Classical in
/-- Random probe plots assemble to random plots. On a piece of one tag, the
plot patched to an anchor lands in that tag, and that tag's reading accepts it;
`random_of_tags_pieces` glues the pieces. Over an empty source the plot lands
vacuously in the tag the enumeration names at zero. -/
private theorem assembled_random (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (keyed : Keyed.{u, a, x, q} (fun point => S (d (key point)) point) key)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    {E : Predomain.{u, q} (Source.ofMeasurable space)}
    (probe : Probe (fun point => S (d (key point)) point) E)
    {plot : Ω → E.space.Carrier} (accepted : E.space.Random plot) :
    ((ofExternal R).reindex d).total.space.Random (fun seed =>
      assembled d key S run ⟨probe.map (plot seed), probe.lands (plot seed)⟩) := by
  have keys : K.Random (fun seed => key (probe.map (plot seed))) := (keyed probe).1 accepted
  have tagged := d.map_random keys
  let tagIs : ι → Refinement E := fun index =>
    Refinement.preimage (keyed probe).hom (Refinement.ofDiscrete K (fun k => d k = index))
  have tagHolds : ∀ index point, (tagIs index).holds point ↔ d (key (probe.map point)) = index :=
    fun index point => Refinement.ofDiscrete_holds K _ _
  let tagProbe : ∀ index,
      Probe (fun point => d (key point) = index ∧ S index point) (Refine E (tagIs index)) :=
    fun index => ⟨Hom.comp probe.map (forget E (tagIs index)), fun point =>
      ⟨(tagHolds index point.val).mp point.property,
       (congrArg (fun tag => S tag (probe.map point.val))
         ((tagHolds index point.val).mp point.property)).mp (probe.lands point.val)⟩⟩
  let payload : E.space.Carrier → Σ index, (R index).space.Carrier := fun point =>
    ⟨d (key (probe.map point)),
     (run (d (key (probe.map point)))).value ⟨probe.map point, rfl, probe.lands point⟩⟩
  have reads : ∀ (index : ι) {other : Ω → E.space.Carrier}, E.space.Random other →
      (∀ seed, d (key (probe.map (other seed))) = index) →
        SigmaRandom (fun index => (R index).space) (fun seed => payload (other seed)) := by
    intro index other otherRandom lands
    have read := ((run index).along (tagProbe index)).1
      (random := fun seed => ⟨other seed, (tagHolds index (other seed)).mpr (lands seed)⟩) otherRandom
    refine cast (congrArg (SigmaRandom fun index => (R index).space) (funext fun seed => ?_))
      (SigmaRandom.mk index read)
    refine Eq.trans ?_ (run_tag d key S run (probe.map (other seed)) index (lands seed)
      ((show d (key (probe.map (other seed))) = index from lands seed) ▸
        probe.lands (other seed)) (probe.lands (other seed))).symm
    exact congrArg (fun point => (⟨index, (run index).value point⟩ :
      Σ index, (R index).space.Carrier)) (Subtype.ext ((tagProbe index).at_val _))
  refine ⟨keys, ?_⟩
  show SigmaRandom (fun index => (R index).space) (fun seed => payload (plot seed))
  by_cases inhabited : Nonempty Ω
  · refine Space.random_of_tags_pieces space inhabited (Space.sigma fun index => (R index).space)
      tagged (fun index anchor tag => ?_)
    let patched : Ω → E.space.Carrier := fun seed =>
      if d (key (probe.map (plot seed))) = index then plot seed else plot anchor
    have piece := Space.tags_random_measurable space tagged (set := fun other => other = index)
      True.intro
    have patchedRandom : E.space.Random patched :=
      Space.ite_random piece accepted (E.space.constant (plot anchor))
    have lands : ∀ seed, d (key (probe.map (patched seed))) = index := by
      intro seed
      show d (key (probe.map
        (if d (key (probe.map (plot seed))) = index then plot seed else plot anchor))) = index
      split
      · assumption
      · exact tag
    refine cast (congrArg (Space.sigma fun index => (R index).space).Random
      (funext fun seed => ?_)) (reads index patchedRandom lands)
    exact apply_ite payload _ _ _
  · obtain ⟨enumerate, _⟩ := Space.sigma_random_countable_range _ tagged
    exact reads (enumerate 0) accepted fun seed => (inhabited ⟨seed⟩).elim

/-- The assembled value is continuous along every probe. A chain keeps one key,
and on the points of one key the value is that key's reading, a morphism. -/
private theorem assembled_continuous (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (keyed : Keyed.{u, a, x, q} (fun point => S (d (key point)) point) key)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    {E : Predomain.{u, q} (Source.ofMeasurable space)}
    (probe : Probe (fun point => S (d (key point)) point) E) :
    E.order.Continuous ((ofExternal R).reindex d).total.order (fun point =>
      assembled d key S run ⟨probe.map point, probe.lands point⟩) := by
  have constant : ∀ {first second}, E.order.le first second →
      key (probe.map first) = key (probe.map second) :=
    fun below => (keyed probe).2.monotone below
  let keyIs : K.Carrier → Refinement E := fun k =>
    Refinement.preimage (keyed probe).hom (Refinement.ofDiscrete K (fun other => other = k))
  have keyHolds : ∀ k point, (keyIs k).holds point ↔ key (probe.map point) = k :=
    fun k point => Refinement.ofDiscrete_holds K _ _
  let keyProbe : ∀ k,
      Probe (fun point => d (key point) = d k ∧ S (d k) point) (Refine E (keyIs k)) :=
    fun k => ⟨Hom.comp probe.map (forget E (keyIs k)), fun point =>
      ⟨congrArg d ((keyHolds k point.val).mp point.property),
       (congrArg (fun other => S (d other) (probe.map point.val))
         ((keyHolds k point.val).mp point.property)).mp (probe.lands point.val)⟩⟩
  let fibreRead : ∀ k, Hom (Refine E (keyIs k)) ((ofExternal R).reindex d).total := fun k =>
    Hom.comp (((ofExternal R).reindex d).fibreMk k)
      (Hom.comp (reindexExternalFibreMap d R k) ((run (d k)).read (keyProbe k)))
  have agrees : ∀ k point (holds : (keyIs k).holds point),
      fibreRead k ⟨point, holds⟩ = assembled d key S run ⟨probe.map point, probe.lands point⟩ := by
    intro k point holds
    refine Eq.trans ?_ (run_key d key S run (probe.map point) k ((keyHolds k point).mp holds)
      ((congrArg (fun other => S (d other) (probe.map point)) ((keyHolds k point).mp holds)).mp
        (probe.lands point)) (probe.lands point)).symm
    exact congrArg (Sigma.mk (β := fun k => (R (d k)).space.Carrier) k)
      ((reindexExternalFibreMap_apply d R k _).trans ((Regional.read_apply _ _ _).trans
        (congrArg (run (d k)).value (Subtype.ext ((keyProbe k).at_val ⟨point, holds⟩)))))
  refine ⟨fun {first second} below => ?_, fun chain increasing => ?_⟩
  · have firstAt : (keyIs (key (probe.map first))).holds first := (keyHolds _ first).mpr rfl
    have secondAt : (keyIs (key (probe.map first))).holds second :=
      (keyHolds _ second).mpr (constant below).symm
    rw [← agrees _ first firstAt, ← agrees _ second secondAt]
    exact (fibreRead _).property.monotone below
  · let k := key (probe.map (chain 0))
    have inside : ∀ n, (keyIs k).holds (chain n) := fun n =>
      (keyHolds k (chain n)).mpr (constant (increasing 0 n (Nat.zero_le n))).symm
    let lifted : Nat → (Refine E (keyIs k)).space.Carrier := fun n => ⟨chain n, inside n⟩
    have liftedChain : (Refine E (keyIs k)).order.Chain lifted := increasing
    have supAt : (keyIs k).holds (E.order.sup chain increasing) :=
      (keyHolds k _).mpr (constant (E.order.below_sup chain increasing 0)).symm
    refine (agrees k _ supAt).symm.trans (((fibreRead k).property.preserves lifted
      liftedChain).trans ?_)
    exact CPO.sup_congr _ _ _ (funext fun n => agrees k (chain n) (inside n))

/-- Dependent regional assembly. Per tag `i`, a region `S i` and a regional
reading into `R i` on the part of `S i` whose key has tag `i`. The assembly
reads the region that asks, at each point, only for its own tag's region, into
the total of `d^* R`, keeping the full key. -/
noncomputable def assembleRegional (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (keyed : Keyed.{u, a, x, q} (fun point => S (d (key point)) point) key)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index)) :
    Regional.{u, a, max x r, q} (fun point => S (d (key point)) point)
      ((ofExternal R).reindex d).total :=
  ⟨assembled d key S run, fun probe =>
    IsHom.congr (f := fun point => assembled d key S run ⟨probe.map point, probe.lands point⟩)
      (fun point => congrArg (assembled d key S run) (Subtype.ext (probe.at_val point)).symm)
      ⟨fun accepted => assembled_random d key S keyed run probe accepted,
       assembled_continuous d key S keyed run probe⟩⟩

theorem assembleRegional_value (key : D.space.Carrier → K.Carrier) (S : ι → Region D)
    (keyed : Keyed.{u, a, x, q} (fun point => S (d (key point)) point) key)
    (run : ∀ index,
      Regional.{u, a, r, q} (fun point => d (key point) = index ∧ S index point) (R index))
    (point : D.space.Carrier) (inside : S (d (key point)) point) :
    (assembleRegional d key S keyed run).value ⟨point, inside⟩ =
      ⟨key point, (run (d (key point))).value ⟨point, rfl, inside⟩⟩ :=
  id rfl

end Assembly

/-! ### Case analysis on a tag -/

section Case

variable {space : Probability.Measure.Space Ω} {D : Predomain.{u, a} (Source.ofMeasurable space)}
  {ι : Type w} {Y : Predomain.{u, y} (Source.ofMeasurable space)}

/-- Case analysis on a tag into one predomain: the assembly with the tag as its
own key, followed by `constantTotal`. A key `key` with tags `d` cases through
the tag `d ∘ key`, keyed by `Keyed.tag`. -/
noncomputable def regionalCase (tag : D.space.Carrier → ι) (S : ι → Region D)
    (keyed : Keyed.{u, a, w, q} (K := Space.tags (Source.ofMeasurable space) ι)
      (fun point => S (tag point) point) tag)
    (cases : ∀ index, Regional.{u, a, y, q} (fun point => tag point = index ∧ S index point) Y) :
    Regional.{u, a, y, q} (fun point => S (tag point) point) Y :=
  Regional.postcomp (constantTotal (QuasiBorel.Hom.identity (Space.tags (Source.ofMeasurable space) ι)) Y)
    (assembleRegional (QuasiBorel.Hom.identity _) tag S keyed cases)

theorem regionalCase_value (tag : D.space.Carrier → ι) (S : ι → Region D)
    (keyed : Keyed.{u, a, w, q} (K := Space.tags (Source.ofMeasurable space) ι)
      (fun point => S (tag point) point) tag)
    (cases : ∀ index, Regional.{u, a, y, q} (fun point => tag point = index ∧ S index point) Y)
    (point : D.space.Carrier) (inside : S (tag point) point) :
    (regionalCase tag S keyed cases).value ⟨point, inside⟩ =
      (cases (tag point)).value ⟨point, rfl, inside⟩ :=
  (Regional.postcomp_value _ _ _).trans (constantTotal_apply _ _ _ _)

end Case

/-! ### Pairs of sections -/

section Pair

variable {space : Probability.Measure.Space Ω} {K : Space.{u, x} (Source.ofMeasurable space)}
  {ι : Type w} (d : QuasiBorel.Hom K (Space.tags (Source.ofMeasurable space) ι))
  {E : ι → Predomain.{u, r} (Source.ofMeasurable space)}
  {E' : ι → Predomain.{u, y} (Source.ofMeasurable space)}

/-- One side of a pair of sections at a key, read through `tagProject` on the
part of tag `index`. -/
private noncomputable def sideRead (inhabited : Nonempty Ω)
    {C : Predomain.{u, a} (Source.ofMeasurable space)} (A : ι → Predomain.{u, v} (Source.ofMeasurable space))
    (select : Hom C (product ((ofExternal A).reindex d).sections (discrete K))) (index : ι) :
    Regional.{u, a, v, a} (fun point => d (select point).2 = index ∧ True) (A index) :=
  Regional.precomp (tagProject inhabited A index)
    (Regional.ofHom _ (Hom.comp (reindexTotal d (ofExternal A))
      (Hom.comp ((ofExternal A).reindex d).sectionEvaluate select)))
    (fun point => by
      rw [Regional.ofHom_value]
      exact (congrArg d ((select point.val).1.property (select point.val).2)).trans point.property.1)

/-- The pairing of two sections, as a map into the total of the pair family:
the assembly of the two sides' tag reads, read on the full region. -/
private noncomputable def pairRead (inhabited : Nonempty Ω) :
    Hom (product (product ((ofExternal E).reindex d).sections ((ofExternal E').reindex d).sections)
        (discrete K))
      ((ofExternal (fun index => product (E index) (E' index))).reindex d).total :=
  (assembleRegional d (second (product ((ofExternal E).reindex d).sections
      ((ofExternal E').reindex d).sections) (discrete K)).val.toFun (fun _ _ => True)
    (Keyed.ofHom _ (second _ _))
    (fun index => Regional.pair
      (sideRead d inhabited E (pair (Hom.comp (first _ _) (first _ _)) (second _ _)) index)
      (sideRead d inhabited E' (pair (Hom.comp (second _ _) (first _ _)) (second _ _)) index))).toHom

private theorem pairRead_apply (inhabited : Nonempty Ω)
    (point : (product ((ofExternal E).reindex d).sections
      ((ofExternal E').reindex d).sections).space.Carrier) (key : K.Carrier) :
    pairRead d inhabited (point, key) =
      ⟨key, (((ofExternal E).reindex d).sectionAt (Prod.fst point) key,
        ((ofExternal E').reindex d).sectionAt (Prod.snd point) key)⟩ := by
  unfold pairRead
  refine (Regional.toHom_apply _ _).trans ?_
  refine congrArg (Sigma.mk key) ?_
  refine (Regional.pair_value _ _ _).trans ?_
  unfold sideRead
  refine Prod.ext ?_ ?_
  · exact (Regional.precomp_value _ _ _ _).trans
      ((congrArg (fun value => (tagProject inhabited E (d key)).value value)
        (Subtype.ext (Regional.ofHom_value _ _ _))).trans
        (tagProject_value inhabited E (d key)
          ⟨reindexTotal d (ofExternal E) (((ofExternal E).reindex d).sectionEvaluate (point.1, key)),
            congrArg d (point.1.property key)⟩))
  · exact (Regional.precomp_value _ _ _ _).trans
      ((congrArg (fun value => (tagProject inhabited E' (d key)).value value)
        (Subtype.ext (Regional.ofHom_value _ _ _))).trans
        (tagProject_value inhabited E' (d key)
          ⟨reindexTotal d (ofExternal E') (((ofExternal E').reindex d).sectionEvaluate (point.2, key)),
            congrArg d (point.2.property key)⟩))

/-- Two sections over the same keys give a section of the pointwise product
family. Both sides are read through `tagProject`, so it needs an inhabited
source: over the empty source, with `E true` and `E' false` empty and the other
two fibres terminal, each family's empty section exists over the empty key
space, but no tag's product fibre accepts their pair. -/
noncomputable def externalSectionsPair (inhabited : Nonempty Ω) :
    Hom (product ((ofExternal E).reindex d).sections ((ofExternal E').reindex d).sections)
      ((ofExternal (fun index => product (E index) (E' index))).reindex d).sections :=
  ((ofExternal (fun index => product (E index) (E' index))).reindex d).sectionCurry
    (pairRead d inhabited)
    (fun point key => congrArg Sigma.fst (pairRead_apply d inhabited point key))

theorem sectionAt_externalSectionsPair (inhabited : Nonempty Ω)
    (point : (product ((ofExternal E).reindex d).sections
      ((ofExternal E').reindex d).sections).space.Carrier) (key : K.Carrier) :
    ((ofExternal (fun index => product (E index) (E' index))).reindex d).sectionAt
        (externalSectionsPair d inhabited point) key =
      (((ofExternal E).reindex d).sectionAt (Prod.fst point) key,
        ((ofExternal E').reindex d).sectionAt (Prod.snd point) key) :=
  sectionAt_eq _ _ (pairRead_apply d inhabited point key)

theorem externalSectionsMap_first_pair (inhabited : Nonempty Ω) :
    Hom.comp (externalSectionsMap d (fun index => first (E index) (E' index)))
        (externalSectionsPair d inhabited) =
      first _ _ :=
  Hom.ext fun point => sections_ext _ fun key => by
    show ((ofExternal E).reindex d).sectionAt
      (externalSectionsMap d _ (externalSectionsPair d inhabited point)) key = _
    rw [externalSectionsMap_apply, sectionAt_externalSectionsPair]
    rfl

theorem externalSectionsMap_second_pair (inhabited : Nonempty Ω) :
    Hom.comp (externalSectionsMap d (fun index => second (E index) (E' index)))
        (externalSectionsPair d inhabited) =
      second _ _ :=
  Hom.ext fun point => sections_ext _ fun key => by
    show ((ofExternal E').reindex d).sectionAt
      (externalSectionsMap d _ (externalSectionsPair d inhabited point)) key = _
    rw [externalSectionsMap_apply, sectionAt_externalSectionsPair]
    rfl

end Pair

end PredomainFamily

end

end Probability.QuasiBorel.Domain
