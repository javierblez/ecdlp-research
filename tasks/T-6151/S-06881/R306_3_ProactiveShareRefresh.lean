import Mathlib.Tactic

namespace ECDLP.R306

/-- Proactive secret-sharing zero-polynomial refresh preserves the reconstructed secret `a0`. -/
theorem proactive_share_refresh (a0 a1 b1 x1 x2 s1p s2p : ℤ)
    (hs1 : s1p = (a0 + a1 * x1) + b1 * x1)
    (hs2 : s2p = (a0 + a1 * x2) + b1 * x2) :
    (x2 - x1) * a0 = x2 * s1p - x1 * s2p := by
  subst hs1 hs2; ring

end ECDLP.R306
