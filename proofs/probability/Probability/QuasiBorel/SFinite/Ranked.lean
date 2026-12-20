module

public import Probability.QuasiBorel.Ranked
public import Probability.QuasiBorel.SFinite.Iteration
meta import Trust.Claim

/-!
# Least laws of ranked recursions

A positive map's least law is a fixed point (`least_unfold`). Where the map is
guarded by a rank, a guarded operator has one fixed point
(`Ranking.rankedFix_unique`), so the least law is the ranked fixed point
(`least_eq_rankedFix`): a recursion whose calls lower a rank means the same
read as a least fixed point or by well-founded unfolding.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

universe u v w

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}

/-- Where a positive map is guarded by a rank, its least law is the ranked
fixed point. -/
@[trust_claim] theorem least_eq_rankedFix (ranking : Ranking.{0, u, w} X) (F : PositiveMap X Y X Y)
    (guarded : ranking.Guarded F.operator) :
    least F = ranking.rankedFix (zero Y) F.operator :=
  ranking.rankedFix_unique guarded (zero Y) (least_unfold F)

end

end Probability.QuasiBorel.SFinite
