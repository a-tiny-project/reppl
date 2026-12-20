module

public import Probability.Domain.FixedPoint

/-!
# Scott-open predicates

A predicate on a CPO is Scott open when it is closed upward and the supremum
of an increasing `ω`-chain lies in it only if some stage already does. A
Scott-open predicate is closed under chain suprema, since every stage lies
below the supremum. Every predicate on the discrete CPO is Scott open
(`discrete_scottOpen`), and continuous maps pull Scott-open predicates back to
Scott-open predicates (`scottOpen_preimage`).

`CPO` supplies suprema of increasing `ω`-chains only, so openness is stated for
those chains. Directed suprema beyond `ω`-chains are not considered.
-/

set_option autoImplicit false

namespace Probability.Domain.CPO

public section

universe u v

variable {α : Type u} {β : Type v}

/-- A Scott-open predicate for `ω`-chains: closed upward, and reached by the
supremum of an increasing `ω`-chain only if some stage already lies in it. -/
@[expose] def ScottOpen (D : CPO α) (region : α → Prop) : Prop :=
  (∀ {lower upper : α}, D.le lower upper → region lower → region upper) ∧
    ∀ (chain : Nat → α) (increasing : D.Chain chain),
      region (D.sup chain increasing) → ∃ index, region (chain index)

/-- A Scott-open predicate is closed under chain suprema. -/
theorem scottOpen_admissible (D : CPO α) {region : α → Prop} (scottOpen : D.ScottOpen region) :
    D.Admissible region :=
  fun chain increasing holds => scottOpen.1 (D.below_sup chain increasing 0) (holds 0)

/-- On the discrete CPO every predicate is Scott open: chains are constant. -/
theorem discrete_scottOpen (region : α → Prop) : (discrete α).ScottOpen region :=
  ⟨fun below inside => below ▸ inside,
   fun chain increasing inside =>
    ⟨0, ((discrete α).below_sup chain increasing 0).symm ▸ inside⟩⟩

/-- A continuous map pulls a Scott-open predicate back to a Scott-open predicate. -/
theorem scottOpen_preimage {D : CPO α} {E : CPO β} {function : α → β}
    (continuous : D.Continuous E function) {region : β → Prop} (scottOpen : E.ScottOpen region) :
    D.ScottOpen (fun point => region (function point)) :=
  ⟨fun below inside => scottOpen.1 (continuous.monotone below) inside,
   fun chain increasing inside =>
    scottOpen.2 (fun index => function (chain index))
      (fun first second order => continuous.monotone (increasing first second order))
      (continuous.preserves chain increasing ▸ inside)⟩

end

end Probability.Domain.CPO
