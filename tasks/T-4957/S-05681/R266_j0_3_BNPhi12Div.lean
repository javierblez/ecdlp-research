import Mathlib.Tactic

namespace ECDLP.R266J0

/-- Barreto-Naehrig exact embedding-degree-12 divisibility (`n(u) | Phi_12(p(u))`):
    using `Phi_12(6u^2) = n(u) * n(-u)` and `p(u) - 6u^2 = n(u)`,
    `p(u)^4 - p(u)^2 + 1 = n(u) * (n(-u) + (p(u) + 6u^2) * (p(u)^2 + 36u^4 - 1))`. -/
theorem bn_phi12_div {R : Type*} [CommRing R]
    (u : R) :
    let p := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
    let n := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    let n_neg := 36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1
    p ^ 4 - p ^ 2 + 1 = n * (n_neg + (p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1)) := by
  dsimp only
  ring

end ECDLP.R266J0
