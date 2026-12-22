import Mathlib.Tactic

namespace Fp6SparseSqr

theorem fp6_sparse_sqr {R : Type*} [CommRing R]
    (v xi a0 a1 a2 : R) (hv : v ^ 3 = xi) :
    (a0 + a1 * v + a2 * v ^ 2) ^ 2 =
    (a0 ^ 2 + 2 * a1 * a2 * xi) +
    (2 * a0 * a1 + a2 ^ 2 * xi) * v +
    (2 * a0 * a2 + a1 ^ 2) * v ^ 2 := by
  linear_combination (2 * a1 * a2 + a2 ^ 2 * v) * hv

end Fp6SparseSqr
