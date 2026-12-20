module

public import Probability.QuasiBorel.Domain.Powerdomain.Cast
public import Probability.QuasiBorel.Domain.Display
public import Probability.QuasiBorel.Measurable.Induced

/-!
# Descent of binds through source presentations

A source `m : E → Z` is presented by `q : T D → Z` when continuous maps that
agree after `q` agree after `m` (`Determining`). A continuation's Kleisli
extension descends through `q` when it factors as `run ∘ q`
(`BindDescent`), and then the bind of the source is `run ∘ m`, the same for
every descent (`bindDescent_unique`). Pointwise coverage, `∀ e, ∃ u, q u = m e`,
certifies the premise with no continuous selection (`determining_of_covers`).
This is the determining-source form of Pro's types report §1.4.

The intrinsic source is the identity presentation (`BindDescent.intrinsic`), and
a supplied lift through `T i` (`SourceLift`) binds as it does
(`sourceLift_bind_intrinsic`). Supplied lifts give no coherent bind in general:
the collision `massOne_inclusion_collision` gives two lifts of one ambient
source with different binds at `η` (`sourceLift_not_coherent`).

Instances:
- an injective comparison `j` with `j ∘ q = T i` (`quotient_bind_eq_lift`);
- a continuous completion `k̄` of `k` along `i` (`BindDescent.completion`).
  Any two continuations that agree after `i` bind alike every source that
  `T i` determines (`completion_bind_coherent`, Pro's types report §6.4);
  two completions of one continuation are the motivating case;
- a left inverse of `T i` (`BindDescent.ofLeftInverse`), which makes every lift
  unique (`sourceLift_law_of_leftInverse`). Continuous retracts give one
  (`map_retract`), and so do Borel–Scott-open domains, through the restriction
  of the cast (`restriction_map_forget`), among them fibres of continuous tags
  into equality-ordered spaces (`fibre_scottOpen`, `fibre_measurable`).

Pro's powerdomain report §1.4, condition (4): `T i` reflects order and random
families exactly when every covered source has exactly one lift
(`reflects_iff_unique_lifts`). The two probes are the two-point chain and the
equality-ordered image of `T i` (`discreteImage`).

Meets of covers, Pro's Phase 2 report A.4. A map that fixes a presentation
fixes every source it covers (`map_comp_of_covers`). A source covered through
a Scott-open measurable refinement and through any refinement is covered
through their meet (`covers_meet_open`): restriction to the open side is
natural along the other inclusion. Inflationary continuous maps whose `T`
fixes a source make it covered through any refinement containing their common
fixed points (`covers_of_inflationary`), through `⊔ₙ (ρσ)ⁿ`. Covers by two
arbitrary refinements give no cover by their meet in general (report A.2).

Mass one is kept by binds of probability continuations, and so by every
descent on the image of its presentation (`descent_probability`).

Not claimed: a descent without a determining premise, a canonical `run` off
the image of `q`, or predomain structure on the image of `T i`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe t u v w x y

variable {D : Predomain.{0, v} realSource} {X : Predomain.{0, w} realSource}
  {E : Predomain.{0, x} realSource} {Y : Predomain.{0, y} realSource}

/-! ### Supplied lifts and descent -/

/-- A supplied lift of an ambient source through `T i` (Pro's powerdomain report
§1.4). It gives a continuous bind of the supplied lift, not a proof-independent
operation on `m`. -/
structure SourceLift (i : Hom D X) (m : Hom E (powerdomain X)) where
  law : Hom E (powerdomain D)
  push : Hom.comp (map i) law = m

/-- The bind of a supplied lift. -/
noncomputable def SourceLift.bind {i : Hom D X} {m : Hom E (powerdomain X)}
    (lift : SourceLift i m) (k : Hom D (powerdomain Y)) : Hom E (powerdomain Y) :=
  Hom.comp (kleisli k) lift.law

theorem SourceLift.bind_eq {i : Hom D X} {m : Hom E (powerdomain X)}
    (lift : SourceLift i m) (k : Hom D (powerdomain Y)) :
    lift.bind k = Hom.comp (kleisli k) lift.law :=
  id rfl

/-- A continuation's Kleisli extension descending through a source presentation
`q : T D → Z` (Pro's types report §1.4). -/
structure BindDescent {Z : Predomain.{0, u} realSource} (q : Hom (powerdomain D) Z)
    (k : Hom D (powerdomain Y)) where
  run : Hom Z (powerdomain Y)
  factor : Hom.comp run q = kleisli k

/-- The source map `m` is determined by `q` at targets in `target`: maps that agree
after `q` agree after `m`. -/
@[expose] def Determining {Z : Predomain.{0, u} realSource} (q : Hom (powerdomain D) Z)
    (m : Hom E Z) (target : Predomain.{0, t} realSource) : Prop :=
  ∀ first second : Hom Z target, Hom.comp first q = Hom.comp second q →
    Hom.comp first m = Hom.comp second m

/-- Pointwise coverage of the source by the presentation. -/
@[expose] def Covers {Z : Predomain.{0, u} realSource} (q : Hom (powerdomain D) Z)
    (m : Hom E Z) : Prop :=
  ∀ point, ∃ law, q law = m point

/-- Pointwise coverage determines the source, with no continuous selection. -/
theorem determining_of_covers {Z : Predomain.{0, u} realSource} (q : Hom (powerdomain D) Z)
    (m : Hom E Z) (target : Predomain.{0, t} realSource) (covers : Covers q m) :
    Determining q m target := by
  intro first second agree
  refine Hom.ext (fun point => ?_)
  obtain ⟨law, reads⟩ := covers point
  show first (m point) = second (m point)
  rw [← reads]
  exact congrArg (fun composite : Hom (powerdomain D) target => composite law) agree

/-- Two descents of one continuation bind a determined source alike. -/
theorem bindDescent_unique {Z : Predomain.{0, u} realSource} {q : Hom (powerdomain D) Z}
    {k : Hom D (powerdomain Y)} (m : Hom E Z) (first second : BindDescent q k)
    (determining : Determining q m (powerdomain Y)) :
    Hom.comp first.run m = Hom.comp second.run m :=
  determining first.run second.run (first.factor.trans second.factor.symm)

/-! ### Meets of covers -/

/-- A map that fixes a presentation fixes every source the presentation covers. -/
theorem map_comp_of_covers (i : Hom D X) (closure : Hom X X) (m : Hom E (powerdomain X))
    (covers : Covers (map i) m) (fixes : Hom.comp closure i = i) :
    Hom.comp (map closure) m = m := by
  refine Hom.ext (fun point => ?_)
  obtain ⟨law, reads⟩ := covers point
  show map closure (m point) = m point
  rw [← reads]
  have pushed : map (Hom.comp closure i) law = map closure (map i law) :=
    congrArg (fun morphism : Hom (powerdomain D) (powerdomain X) => morphism law)
      (map_comp i closure)
  rw [fixes] at pushed
  exact pushed.symm

/-- The pullback of `r` to the refinement `s`. -/
private abbrev pullback (r s : Refinement X) : Refinement (Refine X s) :=
  Refinement.preimage (forget X s) r

private theorem pullback_scottOpen (r s : Refinement X) (scottOpen : X.order.ScottOpen r.holds) :
    (Refine X s).order.ScottOpen (pullback r s).holds :=
  CPO.scottOpen_preimage (forget X s).property scottOpen

private theorem pullback_measurable (r s : Refinement X)
    (measurable : X.space.toMeasurable.Measurable r.holds) :
    (Refine X s).space.toMeasurable.Measurable (pullback r s).holds :=
  Probability.QuasiBorel.Hom.toMeasurable (forget X s).val measurable

/-- The pullback's points, as points of `r`. -/
private noncomputable abbrev pullbackInclusion (r s : Refinement X) :
    Hom (Refine (Refine X s) (pullback r s)) (Refine X r) :=
  refine (Hom.comp (forget X s) (forget (Refine X s) (pullback r s))) (fun point => point.property)

/-- Restriction to a Scott-open measurable `r` is natural along the inclusion
of `s`: restricting in `Refine X s` to the pullback of `r`, then including in
`r`, is restricting in `X` after `T i_s`. The casts agree inside `r` by
returning the same point, and outside by both being zero. -/
private theorem restriction_natural (r s : Refinement X) (scottOpen : X.order.ScottOpen r.holds)
    (measurable : X.space.toMeasurable.Measurable r.holds) :
    Hom.comp (map (pullbackInclusion r s))
        (restriction (Refine X s) (pullback r s) (pullback_scottOpen r s scottOpen)
          (pullback_measurable r s measurable)) =
      Hom.comp (restriction X r scottOpen measurable) (map (forget X s)) := by
  have square : Hom.comp (map (pullbackInclusion r s))
        (cast (Refine X s) (pullback r s) (pullback_scottOpen r s scottOpen)
          (pullback_measurable r s measurable)) =
      Hom.comp (cast X r scottOpen measurable) (forget X s) := by
    refine Hom.ext (fun point => ?_)
    show map (pullbackInclusion r s) (cast (Refine X s) (pullback r s) _ _ point) =
      cast X r scottOpen measurable point.val
    rw [cast_apply, cast_apply]
    by_cases inside : r.holds point.val
    · rw [castValue_inside (r := pullback r s) inside, castValue_inside inside]
      exact congrArg (fun morphism : Hom (Refine (Refine X s) (pullback r s))
        (powerdomain (Refine X r)) => morphism ⟨point, inside⟩) (map_comp_pure (pullbackInclusion r s))
    · rw [castValue_outside (r := pullback r s) inside, castValue_outside inside]
      exact zero_bind _
  rw [restriction_eq, restriction_eq, kleisli_comp_map, ← square]
  exact kleisli_comp _ _

/-- Report A.4, one open side: a source covered through a Scott-open measurable
refinement `r` and through any refinement `s` is covered through their meet.
Restrict the `s`-cover to the pullback of `r`; by naturality its image is the
restriction of the source to `r`, which `r`'s cover makes the source. -/
theorem covers_meet_open (r s : Refinement X) (scottOpen : X.order.ScottOpen r.holds)
    (measurable : X.space.toMeasurable.Measurable r.holds) (m : Hom E (powerdomain X))
    (byOpen : Covers (map (forget X r)) m) (byOther : Covers (map (forget X s)) m) :
    Covers (map (forget X (Refinement.meet (fun index : Bool => bif index then r else s)))) m := by
  intro point
  obtain ⟨openLaw, openReads⟩ := byOpen point
  obtain ⟨otherLaw, otherReads⟩ := byOther point
  let inMeet : Hom (Refine (Refine X s) (pullback r s))
      (Refine X (Refinement.meet (fun index : Bool => bif index then r else s))) :=
    refine (Hom.comp (forget X s) (forget (Refine X s) (pullback r s)))
      (fun inner index => match index with
        | true => inner.property
        | false => inner.val.property)
  let restricted := restriction (Refine X s) (pullback r s) (pullback_scottOpen r s scottOpen)
    (pullback_measurable r s measurable) otherLaw
  refine ⟨map inMeet restricted, ?_⟩
  have through : Hom.comp (forget X _) inMeet = Hom.comp (forget X r) (pullbackInclusion r s) :=
    Hom.ext (fun _ => rfl)
  have imaged : map (forget X _) (map inMeet restricted) =
      map (forget X r) (map (pullbackInclusion r s) restricted) :=
    (congrArg (fun morphism : Hom _ (powerdomain X) => morphism restricted)
      (map_comp inMeet (forget X _))).symm.trans
      ((congrArg (fun morphism => map morphism restricted) through).trans
        (congrArg (fun morphism : Hom _ (powerdomain X) => morphism restricted)
          (map_comp (pullbackInclusion r s) (forget X r))))
  have natural : map (pullbackInclusion r s) restricted =
      restriction X r scottOpen measurable (map (forget X s) otherLaw) :=
    congrArg (fun morphism : Hom _ (powerdomain (Refine X r)) => morphism otherLaw)
      (restriction_natural r s scottOpen measurable)
  have recovered : restriction X r scottOpen measurable (map (forget X r) openLaw) = openLaw :=
    congrArg (fun morphism : Hom _ (powerdomain (Refine X r)) => morphism openLaw)
      (restriction_map_forget X r scottOpen measurable)
  rw [imaged, natural, otherReads, ← openReads, recovered]

/-- Report A.4, closure operators: when `T ρ` and `T σ` fix a source, for
inflationary continuous `ρ, σ`, every refinement containing their common fixed
points covers it. `h = ⊔ₙ (ρσ)ⁿ` lands in the common fixed points, and `T h`
fixes the source by (A10). Idempotence is not needed. -/
theorem covers_of_inflationary (first second : Hom X X)
    (firstInflationary : ∀ point, X.order.le point (first point))
    (secondInflationary : ∀ point, X.order.le point (second point)) (t : Refinement X)
    (fixed : ∀ point, first point = point → second point = point → t.holds point)
    (m : Hom E (powerdomain X)) (firstFixes : Hom.comp (map first) m = m)
    (secondFixes : Hom.comp (map second) m = m) : Covers (map (forget X t)) m := by
  let step : Hom X X := Hom.comp first second
  let iterate : Nat → Hom X X := fun index =>
    Nat.rec (motive := fun _ => Hom X X) (Hom.identity X) (fun _ previous => Hom.comp step previous)
      index
  have increasing : (exponential X X).order.Chain iterate :=
    CPO.chain_of_succ _ (fun index point =>
      X.order.trans (secondInflationary (iterate index point)) (firstInflationary _))
  let closure : Hom X X := (exponential X X).order.sup iterate increasing
  have stable : ∀ point, first (second (closure point)) = closure point := fun point =>
    (step.property.preserves (fun index => iterate index point)
      (fun before after order => increasing before after order point)).trans
      (X.order.sup_shift (fun index => iterate index point)
        (fun before after order => increasing before after order point) 1).symm
  have secondFixed : ∀ point, second (closure point) = closure point := fun point => by
    have below := firstInflationary (second (closure point))
    rw [stable] at below
    exact X.order.antisymm below (secondInflationary _)
  have firstFixed : ∀ point, first (closure point) = closure point := fun point => by
    have equal := stable point
    rw [secondFixed] at equal
    exact equal
  have lands : ∀ point, t.holds (closure point) := fun point =>
    fixed _ (firstFixed point) (secondFixed point)
  have iterateFixes : ∀ index, Hom.comp (map (iterate index)) m = m := by
    intro index
    induction index with
    | zero =>
        exact (congrArg (fun morphism => Hom.comp morphism m) map_identity).trans
          (Hom.identity_left m)
    | succ index previous =>
        show Hom.comp (map (Hom.comp (Hom.comp first second) (iterate index))) m = m
        rw [map_comp, map_comp, Hom.comp_assoc, Hom.comp_assoc, previous, secondFixes, firstFixes]
  have closureFixes : Hom.comp (map closure) m = m := by
    refine Hom.ext (fun point => ?_)
    show map closure (m point) = m point
    rw [show map closure = _ from (map_continuous X X).preserves iterate increasing]
    exact (powerdomain X).order.sup_eventually (fun index => map (iterate index) (m point)) _ 0
      (m point) (fun index => congrArg (fun morphism : Hom E (powerdomain X) => morphism point)
        (iterateFixes index))
  intro point
  refine ⟨map (refine closure lands) (m point), ?_⟩
  have pushed : map (forget X t) (map (refine closure lands) (m point)) = map closure (m point) :=
    (congrArg (fun morphism : Hom (powerdomain X) (powerdomain X) => morphism (m point))
      (map_comp (refine closure lands) (forget X t))).symm.trans
      (congrArg (fun morphism => map morphism (m point)) (forget_refine closure lands))
  exact pushed.trans (congrArg (fun morphism : Hom E (powerdomain X) => morphism point) closureFixes)

/-! ### The intrinsic source: the identity presentation -/

/-- `q = id`, `run = (>>= k)`. -/
noncomputable def BindDescent.intrinsic (k : Hom D (powerdomain Y)) :
    BindDescent (Hom.identity (powerdomain D)) k where
  run := kleisli k
  factor := Hom.identity_right _

theorem BindDescent.intrinsic_run (k : Hom D (powerdomain Y)) :
    (BindDescent.intrinsic k).run = kleisli k :=
  id rfl

theorem covers_identity (law : Hom E (powerdomain D)) :
    Covers (Hom.identity (powerdomain D)) law :=
  fun point => ⟨law point, rfl⟩

/-- The intrinsic bind is the bind of the supplied lift: `SourceLift` is the
comparison record. -/
theorem sourceLift_bind_intrinsic (i : Hom D X) (m : Hom E (powerdomain X))
    (lift : SourceLift i m) (k : Hom D (powerdomain Y)) :
    lift.bind k = Hom.comp (BindDescent.intrinsic k).run lift.law :=
  id rfl

/-- Supplied lifts give no coherent bind: two lifts of one ambient source along
`P Bool ⊆ T Bool` have different binds at `η` (Pro's powerdomain report §1.2). -/
theorem sourceLift_not_coherent :
    ∃ (m : Hom (terminal realSource) (powerdomain (powerdomain (boolean realSource))))
      (first second : SourceLift (forget (powerdomain (boolean realSource)) (massOne _)) m),
      first.bind (pure _) ≠ second.bind (pure _) := by
  obtain ⟨left, right, differ, equal⟩ := massOne_inclusion_collision
  let inclusion := forget (powerdomain (boolean realSource)) (massOne (boolean realSource))
  let m := Hom.constant (terminal realSource) _ (map inclusion left)
  refine ⟨m, ⟨Hom.constant _ _ left, Hom.ext (fun _ => rfl)⟩,
    ⟨Hom.constant _ _ right, Hom.ext (fun _ => equal.symm)⟩, fun same => differ ?_⟩
  have pointwise := congrArg (fun composite : Hom (terminal realSource) _ => composite ()) same
  exact (bind_pure left).symm.trans (pointwise.trans (bind_pure right))

/-! ### Quotient descent through an injective comparison -/

/-- Through an injective comparison `j` with `j ∘ q = T i`, binding a source
that `j` reads as the ambient one agrees with every supplied lift. -/
theorem quotient_bind_eq_lift {Z : Predomain.{0, u} realSource}
    (i : Hom D X) (q : Hom (powerdomain D) Z) (j : Hom Z (powerdomain X))
    (k : Hom D (powerdomain Y)) (descent : BindDescent q k)
    (ambient : Hom E (powerdomain X)) (m : Hom E Z) (lift : SourceLift i ambient)
    (injective : ∀ first second, j first = j second → first = second)
    (presents : Hom.comp j q = map i) (reads : Hom.comp j m = ambient) :
    Hom.comp descent.run m = lift.bind k := by
  have same : m = Hom.comp q lift.law := Hom.cancel_left j injective (by
    rw [reads, ← Hom.comp_assoc, presents, lift.push])
  rw [same, ← Hom.comp_assoc, descent.factor, SourceLift.bind_eq]

/-! ### Continuous ambient completions -/

/-- A completion `k̄` with `k̄ ∘ i = k` descends `k` through `q = T i`, with
`run = (>>= k̄)`. -/
noncomputable def BindDescent.completion (i : Hom D X) (k : Hom D (powerdomain Y))
    (completion : Hom X (powerdomain Y)) (extending : Hom.comp completion i = k) :
    BindDescent (map i) k where
  run := kleisli completion
  factor := by rw [kleisli_comp_map, extending]

theorem BindDescent.completion_run (i : Hom D X) (k : Hom D (powerdomain Y))
    (completion : Hom X (powerdomain Y)) (extending : Hom.comp completion i = k) :
    (BindDescent.completion i k completion extending).run = kleisli completion :=
  id rfl

/-- Pro's types report §6.4, at a determining presentation: two continuations
that agree after `i` bind alike every source that `T i` determines, with no
continuous lift and no structure on the image. Two completions of one
continuation agree after `i`, and a pointwise cover determines its source
(`determining_of_covers`). -/
theorem completion_bind_coherent (i : Hom D X) (first second : Hom X (powerdomain Y))
    (m : Hom E (powerdomain X)) (agree : Hom.comp first i = Hom.comp second i)
    (determining : Determining (map i) m (powerdomain Y)) :
    Hom.comp (kleisli first) m = Hom.comp (kleisli second) m :=
  determining (kleisli first) (kleisli second)
    (by rw [kleisli_comp_map, kleisli_comp_map, agree])

/-! ### Left inverses of `T i` -/

/-- A left inverse `l` of `T i` descends every continuation, with
`run = (>>= k) ∘ l`. -/
noncomputable def BindDescent.ofLeftInverse {i : Hom D X}
    (inverse : Hom (powerdomain X) (powerdomain D))
    (left : Hom.comp inverse (map i) = Hom.identity (powerdomain D))
    (k : Hom D (powerdomain Y)) : BindDescent (map i) k where
  run := Hom.comp (kleisli k) inverse
  factor := by rw [Hom.comp_assoc, left, Hom.identity_right]

theorem BindDescent.ofLeftInverse_run {i : Hom D X}
    (inverse : Hom (powerdomain X) (powerdomain D))
    (left : Hom.comp inverse (map i) = Hom.identity (powerdomain D))
    (k : Hom D (powerdomain Y)) :
    (BindDescent.ofLeftInverse inverse left k).run = Hom.comp (kleisli k) inverse :=
  id rfl

/-- A left inverse of `T i` lifts every covered source. -/
noncomputable def SourceLift.ofLeftInverse {i : Hom D X} {m : Hom E (powerdomain X)}
    (inverse : Hom (powerdomain X) (powerdomain D))
    (left : Hom.comp inverse (map i) = Hom.identity (powerdomain D))
    (covers : Covers (map i) m) : SourceLift i m where
  law := Hom.comp inverse m
  push := Hom.ext (fun point => by
    obtain ⟨law, reads⟩ := covers point
    show map i (inverse (m point)) = m point
    rw [← reads]
    exact congrArg (map i) (congrArg (fun composite : Hom _ _ => composite law) left))

theorem SourceLift.ofLeftInverse_law {i : Hom D X} {m : Hom E (powerdomain X)}
    (inverse : Hom (powerdomain X) (powerdomain D))
    (left : Hom.comp inverse (map i) = Hom.identity (powerdomain D))
    (covers : Covers (map i) m) :
    (SourceLift.ofLeftInverse inverse left covers).law = Hom.comp inverse m :=
  id rfl

/-- A left inverse of `T i` makes every lift unique, so supplied lifts bind
coherently. -/
theorem sourceLift_law_of_leftInverse {i : Hom D X} {m : Hom E (powerdomain X)}
    (inverse : Hom (powerdomain X) (powerdomain D))
    (left : Hom.comp inverse (map i) = Hom.identity (powerdomain D))
    (lift : SourceLift i m) : lift.law = Hom.comp inverse m :=
  (Hom.identity_left lift.law).symm.trans
    ((congrArg (fun composite => Hom.comp composite lift.law) left).symm.trans
      ((Hom.comp_assoc _ _ _).trans (congrArg (Hom.comp inverse) lift.push)))

/-- A continuous retract gives the left inverse `T r`. -/
theorem map_retract (i : Hom D X) (retraction : Hom X D)
    (retracts : Hom.comp retraction i = Hom.identity D) :
    Hom.comp (map retraction) (map i) = Hom.identity (powerdomain D) :=
  (map_comp i retraction).symm.trans ((congrArg map retracts).trans map_identity)

/-- The fibre of a continuous tag into an equality-ordered space is Scott open. -/
theorem fibre_scottOpen {S : Space.{0, y} realSource} (tag : Hom X (discrete S))
    (value : S.Carrier) :
    X.order.ScottOpen (Refinement.preimage tag (Refinement.ofDiscrete S (· = value))).holds :=
  CPO.scottOpen_preimage tag.property (CPO.discrete_scottOpen _)

/-- The fibre of a continuous tag is measurable when the singleton is. -/
theorem fibre_measurable {S : Space.{0, y} realSource} (tag : Hom X (discrete S))
    (value : S.Carrier) (singleton : S.toMeasurable.Measurable (· = value)) :
    X.space.toMeasurable.Measurable
      (Refinement.preimage tag (Refinement.ofDiscrete S (· = value))).holds := by
  have same : (Refinement.preimage tag (Refinement.ofDiscrete S (· = value))).holds =
      fun point => tag point = value :=
    funext (fun point => propext (Refinement.ofDiscrete_holds S (· = value) (tag point)))
  rw [same]
  intro random accepted
  exact QuasiBorel.Hom.toMeasurable tag.val @singleton accepted

/-! ### Order reflection (Pro's powerdomain report §1.4, condition (4)) -/

@[expose] def ReflectsOrder (i : Hom D X) : Prop :=
  ∀ first second : (powerdomain D).space.Carrier,
    (powerdomain X).order.le (map i first) (map i second) → (powerdomain D).order.le first second

@[expose] def ReflectsRandom (i : Hom D X) : Prop :=
  ∀ family : Probability.Measure.Real.Carrier → (powerdomain D).space.Carrier,
    (powerdomain X).space.Random (fun seed => map i (family seed)) →
      (powerdomain D).space.Random family

/-- Condition (4) on tests: `T i` reflects order exactly when inequalities on the
tests `f ∘ i` imply inequalities on all tests of `D`. -/
theorem reflectsOrder_iff (i : Hom D X) :
    ReflectsOrder i ↔ ∀ first second : (powerdomain D).space.Carrier,
      (∀ test : Hom X weight,
        ENNReal.le (functional first (Hom.comp test i)) (functional second (Hom.comp test i))) →
      ∀ test : Hom D weight, ENNReal.le (functional first test) (functional second test) := by
  constructor
  · intro reflects first second below
    refine (le_iff first second).mp
      (reflects first second ((le_iff _ _).mpr (fun (test : Hom X weight) => ?_)))
    rw [functional_map, functional_map]
    exact below test
  · intro tested first second below
    refine (le_iff first second).mpr (tested first second (fun (test : Hom X weight) => ?_))
    have reads := (le_iff _ _).mp below test
    rw [functional_map, functional_map] at reads
    exact reads

theorem map_injective_of_reflectsOrder (i : Hom D X) (reflects : ReflectsOrder i) :
    ∀ first second, map i first = map i second → first = second :=
  fun first second equal => (powerdomain D).order.antisymm
    (reflects first second (equal ▸ (powerdomain X).order.refl _))
    (reflects second first (equal ▸ (powerdomain X).order.refl _))

/-- Lifting: if `T i` reflects order and random families, every pointwise
covered source has exactly one lift. -/
theorem sourceLift_of_reflects (i : Hom D X) (m : Hom E (powerdomain X))
    (order : ReflectsOrder i) (random : ReflectsRandom i) (covers : Covers (map i) m) :
    ∃ lift : SourceLift i m, ∀ other : SourceLift i m, other.law = lift.law := by
  have injective := map_injective_of_reflectsOrder i order
  let law : E.space.Carrier → (powerdomain D).space.Carrier :=
    fun point => Classical.choose (covers point)
  have reads : ∀ point, map i (law point) = m point :=
    fun point => Classical.choose_spec (covers point)
  have monotone : ∀ {first second}, E.order.le first second →
      (powerdomain D).order.le (law first) (law second) := fun {first second} below =>
    order _ _ (by rw [reads first, reads second]; exact m.property.monotone below)
  let lifted : Hom E (powerdomain D) :=
    ⟨⟨law, fun {family} accepted => random _ (by
        have same : (fun seed => map i (law (family seed))) = fun seed => m (family seed) :=
          funext (fun seed => reads (family seed))
        rw [same]
        exact m.val.map_random accepted)⟩,
     ⟨monotone, fun chain increasing => injective _ _ (by
        rw [reads, m.property.preserves chain increasing, (map i).property.preserves]
        exact CPO.sup_congr (powerdomain X).order _ _
          (funext (fun index => (reads (chain index)).symm)))⟩⟩
  refine ⟨⟨lifted, Hom.ext reads⟩, fun other => Hom.ext (fun point => injective _ _ ?_)⟩
  exact (congrArg (fun composite : Hom E _ => composite point) other.push).trans (reads point).symm

/-- Conversely, coherence at `k = η` forces injectivity: lifts of constant
sources must agree. -/
theorem map_injective_of_coherent (i : Hom D X)
    (coherent : ∀ (m : Hom (terminal realSource) (powerdomain X)) (first second : SourceLift i m),
      first.bind (pure D) = second.bind (pure D)) :
    ∀ first second, map i first = map i second → first = second := by
  intro first second equal
  have same := coherent (Hom.constant _ _ (map i first))
    ⟨Hom.constant _ _ first, Hom.ext (fun _ => rfl)⟩
    ⟨Hom.constant _ _ second, Hom.ext (fun _ => equal.symm)⟩
  have pointwise := congrArg (fun composite : Hom (terminal realSource) _ => composite ()) same
  exact (bind_pure first).symm.trans (pointwise.trans (bind_pure second))

/-- Lifts of covered sources from the two-point chain reflect order. -/
theorem reflectsOrder_of_lifts (i : Hom D X)
    (injective : ∀ first second, map i first = map i second → first = second)
    (lifts : ∀ m : Hom (finChain.{0, t} realSource 2) (powerdomain X), Covers (map i) m →
      Nonempty (SourceLift i m)) :
    ReflectsOrder i := by
  intro first second below
  let ends : (finChain.{0, t} realSource 2).space.Carrier → (powerdomain D).space.Carrier :=
    fun point => if point.down.val = 0 then first else second
  have endsLe : ∀ {lower upper : (finChain.{0, t} realSource 2).space.Carrier},
      CPO.FinLe lower upper → (powerdomain X).order.le (map i (ends lower)) (map i (ends upper)) := by
    intro lower upper order
    by_cases lowerZero : lower.down.val = 0
    · by_cases upperZero : upper.down.val = 0
      · rw [show ends lower = first from ite_eq_left lowerZero,
          show ends upper = first from ite_eq_left upperZero]
        exact (powerdomain X).order.refl _
      · rw [show ends lower = first from ite_eq_left lowerZero,
          show ends upper = second from ite_eq_right upperZero]
        exact below
    · have upperNonzero : ¬upper.down.val = 0 := by
        unfold CPO.FinLe at order
        omega
      rw [show ends lower = second from ite_eq_right lowerZero,
        show ends upper = second from ite_eq_right upperNonzero]
      exact (powerdomain X).order.refl _
  let m : Hom (finChain.{0, t} realSource 2) (powerdomain X) :=
    Predomain.freeLift (powerdomain X) (fun point => map i (ends point))
      (CPO.finOrder_continuous (powerdomain X).order _ endsLe)
  obtain ⟨lift⟩ := lifts m (fun point => ⟨ends point, rfl⟩)
  have recovers : ∀ point, lift.law point = ends point := fun point =>
    injective _ _ (congrArg (fun composite : Hom _ (powerdomain X) => composite point) lift.push)
  have ordered := lift.law.property.monotone
    (x := (⟨⟨0, by omega⟩⟩ : (finChain.{0, t} realSource 2).space.Carrier))
    (y := ⟨⟨1, by omega⟩⟩) (show CPO.FinLe _ _ from Nat.zero_le 1)
  have zero : lift.law ⟨⟨0, by omega⟩⟩ = first := (recovers _).trans (ite_eq_left rfl)
  have one : lift.law ⟨⟨1, by omega⟩⟩ = second :=
    (recovers _).trans (ite_eq_right (fun equal => Nat.one_ne_zero equal))
  exact Eq.mp (congrArg (fun lower => (powerdomain D).order.le lower second) zero)
    (Eq.mp (congrArg (fun upper => (powerdomain D).order.le (lift.law ⟨⟨0, by omega⟩⟩) upper) one)
      ordered)

/-- The image of `T i` with the equality order and the random families of
`T X`. It is a probe, not Pro's induced supported image, which carries the
order of `T X` and is a predomain only once order reflection holds. -/
noncomputable def discreteImage (i : Hom D X) : Predomain realSource :=
  discrete ((powerdomain X).space.subtype (fun law => ∃ source, map i source = law))

/-- Lifts of covered sources from the image probe reflect random families. -/
theorem reflectsRandom_of_lifts (i : Hom D X)
    (injective : ∀ first second, map i first = map i second → first = second)
    (lifts : ∀ m : Hom (discreteImage i) (powerdomain X), Covers (map i) m →
      Nonempty (SourceLift i m)) :
    ReflectsRandom i := by
  intro family accepted
  let inclusion : Hom (discreteImage i) (powerdomain X) :=
    ⟨Space.subtypeVal _ _, CPO.continuous_from_discrete _ _⟩
  obtain ⟨lift⟩ := lifts inclusion (fun point => point.property)
  let image : Probability.Measure.Real.Carrier → (discreteImage i).space.Carrier :=
    fun seed => ⟨map i (family seed), family seed, rfl⟩
  have same : family = fun seed => lift.law (image seed) := funext (fun seed =>
    injective _ _ (congrArg (fun composite : Hom _ (powerdomain X) => composite (image seed))
      lift.push).symm)
  rw [same]
  exact lift.law.val.map_random (show (discreteImage i).space.Random image from accepted)

/-- Pro's powerdomain report §1.4, condition (4): `T i` reflects order and
random families exactly when every covered source has exactly one lift. -/
theorem reflects_iff_unique_lifts (i : Hom D X) :
    ReflectsOrder i ∧ ReflectsRandom i ↔
      ∀ (E : Predomain.{0, w} realSource) (m : Hom E (powerdomain X)), Covers (map i) m →
        ∃ lift : SourceLift i m, ∀ other : SourceLift i m, other.law = lift.law := by
  constructor
  · rintro ⟨order, random⟩ E m covers
    exact sourceLift_of_reflects i m order random covers
  · intro unique
    have injective : ∀ first second, map i first = map i second → first = second := by
      intro first second equal
      obtain ⟨lift, only⟩ := unique (finChain realSource 2) (Hom.constant _ _ (map i first))
        (fun _ => ⟨first, rfl⟩)
      have laws := (only ⟨Hom.constant _ _ first, Hom.ext (fun _ => rfl)⟩).trans
        (only ⟨Hom.constant _ _ second, Hom.ext (fun _ => equal.symm)⟩).symm
      exact congrArg (fun composite : Hom (finChain.{0, w} realSource 2) _ =>
        composite ⟨⟨0, by omega⟩⟩) laws
    refine ⟨reflectsOrder_of_lifts.{w} i injective (fun m covers => ?_),
      reflectsRandom_of_lifts i injective (fun m covers => ?_)⟩
    · obtain ⟨lift, _⟩ := unique _ m covers
      exact ⟨lift⟩
    · obtain ⟨lift, _⟩ := unique _ m covers
      exact ⟨lift⟩

/-! ### Probability grade -/

/-- A descent keeps mass one on the image of its presentation. -/
theorem descent_probability {Z : Predomain.{0, u} realSource} {q : Hom (powerdomain D) Z}
    {k : Hom D (powerdomain Y)} (descent : BindDescent q k) (law : (powerdomain D).space.Carrier)
    (probability : mass D law = ENNReal.one) (each : ∀ value, mass Y (k value) = ENNReal.one) :
    mass Y (descent.run (q law)) = ENNReal.one := by
  have reads : descent.run (q law) = bind D Y (law, k) :=
    congrArg (fun composite : Hom (powerdomain D) _ => composite law) descent.factor
  rw [reads]
  exact mass_bind_of_probability law k probability each

end

end Probability.QuasiBorel.Domain.Powerdomain
