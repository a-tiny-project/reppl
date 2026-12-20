module

public import RePPL.Ch.Meaning.Square.Flip
public import Probability.QuasiBorel.SFinite.Scale

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Square.Carries

open Probability Probability.QuasiBorel
open Probability.Measure (Measure)
open RePPL.Ch.Meaning.Square

variable {S X Y Z C P : Space.{0, 0} SFinite.realSource}

def Carries (source : SFinite.Law X) (move : Hom X (SFinite.object Y)) (target : SFinite.Law Y) :
    Prop :=
  SFinite.bind source move = target

abbrev Invariant (target : SFinite.Law X) (step : Hom X (SFinite.object X)) : Prop :=
  Carries target step target

theorem Carries.stay (target : SFinite.Law X) : Invariant target (SFinite.unit X) :=
  SFinite.bind_unit target

theorem Carries.seq {first : SFinite.Law X} {middle : SFinite.Law Y} {last : SFinite.Law Z}
    {move : Hom X (SFinite.object Y)} {next : Hom Y (SFinite.object Z)}
    (one : Carries first move middle) (two : Carries middle next last) :
    Carries first (Hom.comp (SFinite.extend next) move) last := by
  unfold Carries at one two ⊢
  rw [← SFinite.bind_assoc, one, two]

noncomputable def cycle : List (Hom X (SFinite.object X)) → Hom X (SFinite.object X)
  | [] => SFinite.unit X
  | step :: rest => Hom.comp (SFinite.extend (cycle rest)) step

theorem Invariant.cycle (target : SFinite.Law X) :
    ∀ steps : List (Hom X (SFinite.object X)),
      (∀ step, step ∈ steps → Invariant target step) → Invariant target (cycle steps)
  | [], _ => Carries.stay target
  | step :: rest, each =>
      Carries.seq (each step (List.mem_cons_self))
        (Invariant.cycle target rest fun other member => each other (List.mem_cons_of_mem _ member))

/-- The kernel of a list with one more element at its end runs the list's
kernel, then that element's. -/
theorem kernel_snoc {α : Type} (k : α → Hom X (SFinite.object X)) (visited : List α) (y : α) :
    FirstOrder.Fold.kernel k (visited ++ [y]) =
      Hom.comp (SFinite.extend (k y)) (FirstOrder.Fold.kernel k visited) :=
  Hom.ext fun point => (FirstOrder.Fold.kernel_append k visited [y] point).trans
    (SFinite.bind_congr rfl fun middle => SFinite.bind_unit (k y middle))

/-- **A chain of carries.** Moves along a list, each carrying the law reached
before its element to the law reached after it, carry the law reached at any
prefix to the law reached at the end. -/
theorem Carries.foldM {α : Type} {move : α → Hom X (SFinite.object X)}
    (reached : List α → SFinite.Law X) (rows : List α)
    (each : ∀ visited y remaining, rows = visited ++ y :: remaining →
      Carries (reached visited) (move y) (reached (visited ++ [y]))) :
    ∀ remaining visited, rows = visited ++ remaining →
      Carries (reached visited) (FirstOrder.Fold.kernel move remaining) (reached rows)
  | [], visited, path => by
      rw [List.append_nil] at path
      subst path
      exact SFinite.bind_unit _
  | y :: remaining, visited, path =>
      Carries.seq (each visited y remaining path)
        (Carries.foldM reached rows each remaining (visited ++ [y]) (by
          rw [path, List.append_assoc, List.singleton_append]))

theorem Commutes.under {T : Space.{0, 0} SFinite.realSource} {entry : Hom S (SFinite.object X)}
    {source : Hom X (SFinite.object Y)} {target : Hom S (SFinite.object T)}
    {exit : Hom T (SFinite.object Y)} (states : SFinite.Law S)
    (square : ∀ state, Commutes entry source target exit state) :
    SFinite.bind (SFinite.bind states entry) source =
      SFinite.bind (SFinite.bind states target) exit := by
  rw [SFinite.bind_assoc, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun state => square state

/-- **A statistic carried along a loop.** A law of states whose statistic has
the first reached law, stepped along a list by targets that each commute with
a move through the statistic, has the last reached law as its statistic, when
each move carries the law reached before its element to the law reached after
it. The squares name no law; the carries name no state. -/
theorem Commutes.foldM_carried {α : Type} {family : Hom S (SFinite.object X)}
    {move : α → Hom X (SFinite.object X)} {target : α → Hom S (SFinite.object S)}
    (reached : List α → SFinite.Law X) (states : SFinite.Law S) (rows : List α)
    (starts : SFinite.bind states family = reached [])
    (square : ∀ y state, Commutes family (move y) (target y) family state)
    (each : ∀ visited y remaining, rows = visited ++ y :: remaining →
      Carries (reached visited) (move y) (reached (visited ++ [y]))) :
    SFinite.bind (SFinite.bind states (FirstOrder.Fold.kernel target rows)) family =
      reached rows := by
  have folded := Commutes.foldM_valid (fun _ => True) (fun y state _ => square y state)
    (fun _ _ _ _ _ _ agree => congrArg _ (Hom.ext fun point => agree point trivial))
  have pasted := Commutes.under states fun state => folded rows state trivial
  have chain : SFinite.bind (reached []) (FirstOrder.Fold.kernel move rows) = reached rows :=
    Carries.foldM reached rows each rows [] rfl
  rw [starts] at pasted
  exact pasted.symm.trans chain

theorem Carries.under {sources : Hom S (SFinite.object X)} {move : Hom X (SFinite.object Y)}
    {targets : Hom S (SFinite.object Y)} (states : SFinite.Law S)
    (each : ∀ state, Carries (sources state) move (targets state)) :
    Carries (SFinite.bind states sources) move (SFinite.bind states targets) := by
  unfold Carries
  rw [SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun state => each state

theorem Carries.through {E : Space.{0, 0} SFinite.realSource} {target : SFinite.Law X}
    {extension : SFinite.Law E} {enter : Hom X (SFinite.object E)}
    {move : Hom E (SFinite.object E)} {leave : Hom E (SFinite.object X)}
    (enters : Carries target enter extension) (keeps : Invariant extension move)
    (leaves : Carries extension leave target) :
    Invariant target
      (Hom.comp (SFinite.extend leave) (Hom.comp (SFinite.extend move) enter)) :=
  Carries.seq (Carries.seq enters keeps) leaves

noncomputable def joint (states : SFinite.Law S) (fibers : Hom S (SFinite.object X)) :
    SFinite.Law (Space.product S X) :=
  SFinite.bind states (SFinite.bindContext fibers (SFinite.unit _))

noncomputable def beside (move : Hom (Space.product S X) (SFinite.object Y)) :
    Hom (Space.product S X) (SFinite.object (Space.product S Y)) :=
  SFinite.bindContext move
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first S X) (Space.first _ _)) (Space.second _ _)))

theorem beside_apply (move : Hom (Space.product S X) (SFinite.object Y)) (state : S.Carrier)
    (value : X.Carrier) :
    beside move (state, value) =
      SFinite.bind (move (state, value)) (Space.curry (SFinite.unit (Space.product S Y)) state) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem Carries.fiberwise {fibers : Hom S (SFinite.object X)} {others : Hom S (SFinite.object Y)}
    {move : Hom (Space.product S X) (SFinite.object Y)} (states : SFinite.Law S)
    (each : ∀ state, Carries (fibers state) (Space.curry move state) (others state)) :
    Carries (joint states fibers) (beside move) (joint states others) := by
  unfold Carries joint
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun state => ?_
  show SFinite.bind (SFinite.bindContext fibers (SFinite.unit _) state) (beside move) =
    SFinite.bindContext others (SFinite.unit _) state
  have carried : SFinite.bind (fibers state) (Space.curry move state) = others state := each state
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, ← carried, SFinite.bind_assoc,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  show SFinite.bind (SFinite.pure _ (state, value)) (beside move) =
    SFinite.bind (move (state, value)) (Space.curry (SFinite.unit (Space.product S Y)) state)
  rw [SFinite.pure_bind]
  exact beside_apply move state value

theorem Invariant.fiberwise {fibers : Hom S (SFinite.object X)}
    {move : Hom (Space.product S X) (SFinite.object X)} (states : SFinite.Law S)
    (each : ∀ state, Invariant (fibers state) (Space.curry move state)) :
    Invariant (joint states fibers) (beside move) :=
  Carries.fiberwise states each

end RePPL.Ch.Meaning.Square.Carries
