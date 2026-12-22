import Mathlib.Tactic

namespace ECDLP.R267J0

/-- BLS24 exact embedding-degree-24 divisibility (`r | Phi_24(p)`):
    given `p - u = h1 * r` and `r = u^8 - u^4 + 1`,
    we have `p^8 - p^4 + 1 = (1 + h1 * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1)) * r`. -/
theorem bls24_phi24_div {R : Type*} [CommRing R]
    (u p r h1 : R)
    (hp : p - u = h1 * r)
    (hr : r = u ^ 8 - u ^ 4 + 1) :
    p ^ 8 - p ^ 4 + 1 = (1 + h1 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1)) * r := by
  linear_combination (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) * hp - hr

end ECDLP.R267J0
