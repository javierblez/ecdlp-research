import Mathlib.Tactic

namespace ECDLP.R279

/-- Pollard rho/kangaroo same-sign collision (`R1 = R2`):
    if `a1 • P + b1 • Q = a2 • P + b2 • Q` and `Q = d • P`, then `((a1 - a2) + (b1 - b2)*d) • P = 0`. -/
theorem pollard_plusmap_collision {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 d : ℤ)
    (hQ : Q = d • P)
    (heq : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    ((a1 - a2) + (b1 - b2) * d) • P = 0 := by
  have hsub : (a1 • P + b1 • Q) - (a2 • P + b2 • Q) = 0 := sub_eq_zero.mpr heq
  rw [add_zsmul, sub_zsmul, sub_mul, sub_zsmul, mul_zsmul, mul_zsmul]
  rw [hQ, ← mul_zsmul, ← mul_zsmul] at hsub
  have hre : a1 • P + -(a2 • P) + (b1 • d • P + -(b2 • d • P)) =
      (a1 • P + (b1 * d) • P) - (a2 • P + (b2 * d) • P) := by
    rw [mul_zsmul, mul_zsmul]; abel
  exact hre.trans hsub

end ECDLP.R279
