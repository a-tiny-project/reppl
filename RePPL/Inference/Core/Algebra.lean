module

public import RePPL.Inference.Core.Guarantee
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Algebra

universe u

@[implicit_reducible] def _root_.RePPL.Inference.Core.Request.Interface.unread {W : Type u} :
    Request.Interface W :=
  ⟨PUnit, fun _ _ => True⟩

namespace Guarantee

def _root_.RePPL.Inference.Core.Guarantee.graph {W : Type u} {C : Type u} (decode : C → W) :
    Guarantee W C :=
  fun exact candidate => decode candidate = exact

end Guarantee

@[trust_claim] theorem sat_qualify_graph {X C : Type u} (anchor : Request X)
    (interface : Request.Interface C) (decode : C → Request.Wit anchor) (target : X)
    (candidate : C) :
    Request.Sat (Guarantee.qualify anchor interface (Guarantee.graph decode)) target candidate ↔
      Request.Sat anchor target (decode candidate) :=
  ⟨fun ⟨_, satisfied, decoded⟩ => by subst decoded; exact satisfied,
    fun satisfied => ⟨decode candidate, satisfied, rfl⟩⟩

@[implicit_reducible] def _root_.RePPL.Inference.Core.Request.sections {X Y A C : Type u}
    (guard : X → A → Prop) (view : (target : X) → (point : A) → guard target point → Y)
    (request : Request Y) (interface : Request.Interface C) (read : C → A → Request.Wit request) :
    Request X :=
  RePPL.Inference.Core.Request.request interface fun target candidate =>
    ∀ (point : A) (holds : guard target point),
      Request.Sat request (view target point holds) (read candidate point)

@[implicit_reducible] def exactLawRequest {W : Type u} (interface : Request.Interface W) :
    Request W :=
  RePPL.Inference.Core.Request.request interface fun target witness => witness = target

@[trust_claim] theorem sat_qualify_exact_iff {X : Type u} (law : Request.Interface X)
    (r : Request X) (target : X) (candidate : Request.Wit r) :
    Request.Sat (Guarantee.qualify (exactLawRequest law) (Request.Iface r) (Request.Sat r)) target
        candidate ↔ Request.Sat r target candidate :=
  ⟨fun ⟨_, exact, satisfied⟩ => exact ▸ satisfied, fun satisfied => ⟨target, rfl, satisfied⟩⟩

@[trust_claim] theorem qualify_exact_eq {X : Type u} (law : Request.Interface X) (r : Request X) :
    Guarantee.qualify (exactLawRequest law) (Request.Iface r) (Request.Sat r) = r :=
  Request.eq_of_sat_iff (sat_qualify_exact_iff law r)

@[implicit_reducible] def _root_.RePPL.Inference.Core.Request.preserve {X Y M : Type u} (first : Request X)
    (second : Request Y) (interface : Request.Interface M)
    (action : M → Request.Wit first → Request.Wit second) : Request (X × Y) :=
  Request.request interface fun targets mover =>
    ∀ witness,
      Request.Sat first targets.1 witness → Request.Sat second targets.2 (action mover witness)

@[trust_claim] theorem sat_preserve {X Y M : Type u} (first : Request X) (second : Request Y)
    (interface : Request.Interface M) (action : M → Request.Wit first → Request.Wit second)
    (source : X) (target : Y) (mover : M) :
    Request.Sat (Request.preserve first second interface action) (source, target) mover ↔
      ∀ witness,
        Request.Sat first source witness → Request.Sat second target (action mover witness) :=
  Iff.rfl

@[implicit_reducible] def _root_.RePPL.Inference.Core.Request.pointwise {A X : Type u}
    (pointRequest : Request X) (interface : Request.Interface (A → Request.Wit pointRequest)) :
    Request (A → X) :=
  Request.request interface fun targets witnesses =>
    ∀ point, Request.Sat pointRequest (targets point) (witnesses point)

@[trust_claim] theorem sat_pointwise {A X : Type u} (pointRequest : Request X)
    (interface : Request.Interface (A → Request.Wit pointRequest)) (targets : A → X)
    (witnesses : A → Request.Wit pointRequest) :
    Request.Sat (Request.pointwise pointRequest interface) targets witnesses ↔
      ∀ point, Request.Sat pointRequest (targets point) (witnesses point) :=
  Iff.rfl

@[trust_claim] theorem sat_preserve_identity {X M : Type u} (request : Request X)
    (interface : Request.Interface M) (action : M → Request.Wit request → Request.Wit request)
    (unit : M) (identity : ∀ witness, action unit witness = witness) (target : X) :
    Request.Sat (Request.preserve request request interface action) (target, target) unit :=
  fun witness satisfied => (identity witness).symm ▸ satisfied

@[trust_claim] theorem sat_preserve_comp {X Y Z M N P : Type u} {first : Request X}
    {second : Request Y} {third : Request Z} {firstInterface : Request.Interface M}
    {secondInterface : Request.Interface N} {combinedInterface : Request.Interface P}
    {firstAction : M → Request.Wit first → Request.Wit second}
    {secondAction : N → Request.Wit second → Request.Wit third}
    {combinedAction : P → Request.Wit first → Request.Wit third} (combine : M → N → P)
    (law : ∀ firstMover secondMover witness,
      combinedAction (combine firstMover secondMover) witness =
        secondAction secondMover (firstAction firstMover witness))
    {source : X} {between : Y} {target : Z} {firstMover : M} {secondMover : N}
    (firstPreserves : Request.Sat (Request.preserve first second firstInterface firstAction)
      (source, between) firstMover)
    (secondPreserves : Request.Sat (Request.preserve second third secondInterface secondAction)
      (between, target) secondMover) :
    Request.Sat (Request.preserve first third combinedInterface combinedAction) (source, target)
      (combine firstMover secondMover) := fun witness satisfied => by
  rw [law]
  exact secondPreserves _ (firstPreserves witness satisfied)

@[trust_claim] theorem sat_preserve_pullback {X Y X' Y' M : Type u} (first : Request X)
    (second : Request Y) (interface : Request.Interface M)
    (action : M → Request.Wit first → Request.Wit second) (firstView : X' → X) (secondView : Y' → Y)
    (targets : X' × Y') (mover : M) :
    Request.Sat
        (Request.preserve (first.pullback firstView) (second.pullback secondView) interface action)
        targets mover ↔
      Request.Sat
        ((Request.preserve first second interface action).pullback
          (fun targets => (firstView targets.1, secondView targets.2)))
        targets mover :=
  Iff.rfl

@[trust_claim] theorem sat_preserve_qualify {X Y C D M : Type u} {first : Request X}
    {second : Request Y} {firstCandidates : Request.Interface C}
    {secondCandidates : Request.Interface D} {firstGuarantee : Guarantee (Request.Wit first) C}
    {secondGuarantee : Guarantee (Request.Wit second) D} {interface : Request.Interface M}
    {action : M → Request.Wit first → Request.Wit second} (candidateAction : M → C → D) {source : X}
    {target : Y} {mover : M}
    (preserves : Request.Sat (Request.preserve first second interface action) (source, target)
      mover)
    (square : ∀ witness candidate,
      Request.Sat first source witness →
        firstGuarantee witness candidate →
        secondGuarantee (action mover witness) (candidateAction mover candidate)) :
    Request.Sat
      (Request.preserve (Guarantee.qualify first firstCandidates firstGuarantee)
        (Guarantee.qualify second secondCandidates secondGuarantee) interface candidateAction)
      (source, target) mover :=
  fun _ ⟨witness, satisfied, guaranteed⟩ =>
    ⟨action mover witness, preserves witness satisfied, square _ _ satisfied guaranteed⟩

@[trust_claim] theorem sat_preserve_graph {X Y C D M : Type u} {first : Request X}
    {second : Request Y} {firstCandidates : Request.Interface C}
    {secondCandidates : Request.Interface D} {firstDecode : C → Request.Wit first}
    {secondDecode : D → Request.Wit second} {interface : Request.Interface M}
    {action : M → Request.Wit first → Request.Wit second} (candidateAction : M → C → D) {source : X}
    {target : Y} {mover : M}
    (preserves : Request.Sat (Request.preserve first second interface action) (source, target)
      mover)
    (commutes : ∀ candidate,
      secondDecode (candidateAction mover candidate) = action mover (firstDecode candidate)) :
    Request.Sat
      (Request.preserve (Guarantee.qualify first firstCandidates (Guarantee.graph firstDecode))
        (Guarantee.qualify second secondCandidates (Guarantee.graph secondDecode)) interface
        candidateAction)
      (source, target) mover :=
  sat_preserve_qualify candidateAction preserves fun _ candidate _ decoded =>
    (commutes candidate).trans (congrArg (action mover) decoded)

end RePPL.Inference.Core.Algebra
