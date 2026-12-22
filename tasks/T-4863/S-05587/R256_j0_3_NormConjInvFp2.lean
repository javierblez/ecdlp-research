import Mathlib.Tactic

namespace ECDLP.R256J0

/-- Norm-conjugate inversion identity in `F_{p^2} = F_p[u] / (u^2 + 1)`:
    given `u^2 = -1` and `n_inv * (a0^2 + a1^2) = 1`,
    `(a0 + a1*u) * (a0 * n_inv + (-a1 * n_inv) * u) = 1`. -/
theorem fp2_norm_conj_inv {R : Type*} [CommRing R]
    (a0 a1 n_inv u : R)
    (hu2 : u ^ 2 = -1)
    (hinv : n_inv * (a0 ^ 2 + a1 ^ 2) = 1) :
    (a0 + a1 * u) * (a0 * n_inv + (-a1 * n_inv) * u) = 1 := by
  linear_combination hinv - a1 ^ 2 * n_inv * hu2

end ECDLP.R256J0
