import Mathlib.Tactic

namespace ECDLP.R269

/-- Feldman VSS quadratic share verification completeness:
    if `C0 = s • P`, `C1 = a1 • P`, `C2 = a2 • P`, and `y = s + a1 * x + a2 * x^2`,
    then `y • P = C0 + x • C1 + (x^2) • C2`. -/
theorem feldman_vss_verify {G : Type*} [AddCommGroup G]
    (P C0 C1 C2 : G) (s a1 a2 x y : ℤ)
    (h0 : C0 = s • P) (h1 : C1 = a1 • P) (h2 : C2 = a2 • P)
    (hy : y = s + a1 * x + a2 * x ^ 2) :
    y • P = C0 + x • C1 + (x ^ 2) • C2 := by
  rw [hy, h0, h1, h2, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm a1 x, mul_comm a2 (x ^ 2)]

end ECDLP.R269
