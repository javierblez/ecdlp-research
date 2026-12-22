import Mathlib.Tactic

namespace ECDLP.R258J0

/-- Norm-cofactor inversion in `F_{p^6} = F_{p^2}[v] / (v^3 - xi)`:
    if `v^3 = xi` and `t_inv * (a0^3 + xi*a1^3 + xi^2*a2^3 - 3*xi*a0*a1*a2) = 1`,
    then `(a0 + a1*v + a2*v^2) * (t_inv * cofactor) = 1`. -/
theorem fp6_cubic_norm_inv {R : Type*} [CommRing R]
    (a0 a1 a2 v xi t_inv : R)
    (hv3 : v ^ 3 = xi)
    (hinv : t_inv * (a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2) = 1) :
    (a0 + a1 * v + a2 * v ^ 2) *
      (t_inv * ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2)) = 1 := by
  have hnorm :
      (a0 + a1 * v + a2 * v ^ 2) *
        ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2) =
      a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 := by
    linear_combination
      (a1 ^ 3 - 2 * a0 * a1 * a2 + xi * a2 ^ 3 + a2 * (a1 ^ 2 - a0 * a2) * v) * hv3
  calc
    (a0 + a1 * v + a2 * v ^ 2) *
        (t_inv * ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2))
      = t_inv * ((a0 + a1 * v + a2 * v ^ 2) *
          ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2)) := by ring
    _ = t_inv * (a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2) := by rw [hnorm]
    _ = 1 := hinv

end ECDLP.R258J0
