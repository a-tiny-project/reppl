module

public import Probability.Analysis.PAP.Disjoint

set_option autoImplicit false

namespace Probability.Analysis.PAP

open Probability.Measure
open Probability.Analysis.Real.FiniteVector
open Probability.Analysis.Real.PowerSeries

/-- Restrict a chosen representation to a c-analytic set by intersecting its
pieces with a disjoint analytic refinement of the set. -/
public noncomputable def PAPRepresentation.restrict {source target : Nat}
    {domain : Set (carrier source)}
    {function : carrier source → carrier target}
    (representation : PAPRepresentation domain function)
    {subset : Set (carrier source)} (subsetAnalytic : CAnalytic subset) :
    PAPRepresentation (Set.inter domain subset) function := by
  classical
  let refinement := Classical.choose (c_analytic_disjoint_refinement subsetAnalytic)
  rcases Classical.choose_spec (c_analytic_disjoint_refinement subsetAnalytic) with
    ⟨refinementAnalytic, refinementPairwise, refinementCover⟩
  let pieces (code : Nat) : Set (carrier source) :=
    Set.inter
      (representation.pieces (Probability.Countable.Pair.decode code).1)
      (refinement (Probability.Countable.Pair.decode code).2)
  let regions (code : Nat) : Set (carrier source) :=
    representation.regions (Probability.Countable.Pair.decode code).1
  let witnesses (code : Nat) : carrier source → carrier target :=
    representation.witnesses (Probability.Countable.Pair.decode code).1
  refine {
    pieces := pieces
    analytic := ?_
    pairwise := ?_
    cover := ?_
    regions := regions
    open_regions := ?_
    witnesses := witnesses
    analytic_witnesses := ?_
    pieces_in_regions := ?_
    agrees := ?_
  }
  · intro code
    exact analytic_set_inter (representation.analytic _)
      (refinementAnalytic _)
  · intro first second different point inFirst inSecond
    let firstPair := Probability.Countable.Pair.decode first
    let secondPair := Probability.Countable.Pair.decode second
    have pairsDifferent : firstPair ≠ secondPair := by
      intro equal
      apply different
      have := congrArg Probability.Countable.Pair.encode equal
      simpa only [firstPair, secondPair,
        Probability.Countable.Pair.encode_decode] using this
    by_cases firstDifferent : firstPair.1 = secondPair.1
    · have secondDifferent : firstPair.2 ≠ secondPair.2 :=
        fun same => pairsDifferent (Prod.ext firstDifferent same)
      exact refinementPairwise firstPair.2 secondPair.2 secondDifferent
        inFirst.2 inSecond.2
    · exact representation.pairwise firstPair.1 secondPair.1
        firstDifferent inFirst.1 inSecond.1
  · apply Set.ext
    intro point
    rw [representation.cover, refinementCover]
    constructor
    · rintro ⟨⟨first, inFirst⟩, ⟨second, inSecond⟩⟩
      exact ⟨Probability.Countable.Pair.encode (first, second), by
        simpa only [pieces, Probability.Countable.Pair.decode_encode, Set.inter]
          using (show representation.pieces first point ∧ refinement second point
            from ⟨inFirst, inSecond⟩)⟩
    · rintro ⟨code, inPiece⟩
      exact ⟨⟨(Probability.Countable.Pair.decode code).1, inPiece.1⟩,
        ⟨(Probability.Countable.Pair.decode code).2, inPiece.2⟩⟩
  · intro code
    exact representation.open_regions _
  · intro code
    exact representation.analytic_witnesses _
  · intro code point member
    exact representation.pieces_in_regions _ member.1
  · intro code point member
    exact representation.agrees _ point member.1

/-- Restrict a partial PAP map to any c-analytic subset of its source. -/
public noncomputable def PartialPAP.restrict {source target : Nat}
    (map : PartialPAP source target)
    {subset : Set (carrier source)} (subsetAnalytic : CAnalytic subset) :
    PartialPAP source target := by
  let domain := Set.inter map.domain subset
  let values : {point : carrier source // domain point} → carrier target :=
    fun point => map.values ⟨point.val, point.property.1⟩
  have domainAnalytic := c_analytic_inter map.c_analytic_domain subsetAnalytic
  have represented : PAPRepresentation domain map.totalize :=
    map.representation.restrict subsetAnalytic
  have same (point : carrier source) (member : domain point) :
      map.totalize point = totalizeValues domain values point := by
    classical
    simp only [totalizeValues, dite_eq_left member, values]
    exact map.totalize_on_domain member.1
  exact {
    domain := domain
    values := values
    c_analytic_domain := domainAnalytic
    representation := represented.congrOnDomain same
  }

/-- Inclusion of a c-analytic subset is a partial PAP identity map. -/
public noncomputable def PartialPAP.inclusion {dimension : Nat}
    {subset : Set (carrier dimension)} (subsetAnalytic : CAnalytic subset) :
    PartialPAP dimension dimension := by
  classical
  let pieces := Classical.choose (c_analytic_disjoint_refinement subsetAnalytic)
  rcases Classical.choose_spec (c_analytic_disjoint_refinement subsetAnalytic) with
    ⟨eachAnalytic, pairwise, cover⟩
  let values : {point : carrier dimension // subset point} → carrier dimension :=
    fun point => point.val
  have represented : PAPRepresentation subset (totalizeValues subset values) := by
    refine {
      pieces := pieces
      analytic := eachAnalytic
      pairwise := pairwise
      cover := cover
      regions := fun _ => Set.univ
      open_regions := fun _ => is_open_univ dimension
      witnesses := fun _ point => point
      analytic_witnesses := ?_
      pieces_in_regions := ?_
      agrees := ?_
    }
    · intro index coordinate
      exact analytic_on_coordinate (is_open_univ dimension) coordinate
    · intro index point member
      exact True.intro
    · intro index point member
      have inSubset : subset point := by
        rw [cover]
        exact ⟨index, member⟩
      simp only [totalizeValues, dite_eq_left inSubset, values]
  exact {
    domain := subset
    values := values
    c_analytic_domain := subsetAnalytic
    representation := represented
  }


/-- A restriction is defined on the map's domain inside the subset. -/
public theorem PartialPAP.restrict_domain {source target : Nat}
    (map : PartialPAP source target)
    {subset : Set (carrier source)} (subsetAnalytic : CAnalytic subset)
    (point : carrier source) :
    (map.restrict subsetAnalytic).domain point ↔ map.domain point ∧ subset point :=
  Iff.rfl

/-- On its domain, a restriction is the map. -/
public theorem PartialPAP.restrict_totalize {source target : Nat}
    (map : PartialPAP source target)
    {subset : Set (carrier source)} (subsetAnalytic : CAnalytic subset)
    {point : carrier source} (member : (map.restrict subsetAnalytic).domain point) :
    (map.restrict subsetAnalytic).totalize point = map.totalize point := by
  rw [PartialPAP.totalize_on_domain _ member, map.totalize_on_domain member.1]
  rfl

end Probability.Analysis.PAP
