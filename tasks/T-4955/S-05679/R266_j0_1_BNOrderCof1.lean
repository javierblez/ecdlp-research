import Mathlib.Tactic

namespace ECDLP.R266J0

/-- Barreto-Naehrig (BN, k=12, j=0) cofactor-1 group-order identity:
    `p(u) + 1 - t(u) = n(u)` where `p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1`,
    `t(u) = 6u^2 + 1`, and `n(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1`. -/
theorem bn_cofactor1_order {R : Type*} [CommRing R]
    (u : R) :
    (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) + 1 - (6 * u ^ 2 + 1) =
      36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1 := by
  ring

end ECDLP.R266J0
