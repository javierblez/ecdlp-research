import Mathlib.Tactic

namespace ECDLP.R265J0

/-- BLS12 exact embedding-degree-12 divisibility (`r | Phi_12(p)`):
    given `p - u = h1 * r` and `r = u^4 - u^2 + 1`,
    we have `p^4 - p^2 + 1 = (1 + h1 * (p + u) * (p^2 + u^2 - 1)) * r`. -/
theorem bls12_phi12_div {R : Type*} [CommRing R]
    (u p r h1 : R)
    (hp : p - u = h1 * r)
    (hr : r = u ^ 4 - u ^ 2 + 1) :
    p ^ 4 - p ^ 2 + 1 = (1 + h1 * (p + u) * (p ^ 2 + u ^ 2 - 1)) * r := by
  linear_combination (p + u) * (p ^ 2 + u ^ 2 - 1) * hp - hr

end ECDLP.R265J0
