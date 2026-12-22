import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R214_j0_2

/-- Exact Montgomery-domain multiplication identity over any CommRing:
    Rd*Rinv = 1 + k*N and t*Rd = (a*Rd)*(b*Rd) + m*N imply
    t - a*b*Rd = (m*Rinv + a*b*Rd*k - t*k)*N. -/
theorem montgomery_prod_exact {R : Type*} [CommRing R] (m N t Rd Rinv k a b : R)
    (hinv : Rd * Rinv = 1 + k * N) (hredc : t * Rd = (a * Rd) * (b * Rd) + m * N) :
    t - a * b * Rd = (m * Rinv + a * b * Rd * k - t * k) * N := by
  linear_combination Rinv * hredc - (t - a * b * Rd) * hinv

end R214_j0_2
