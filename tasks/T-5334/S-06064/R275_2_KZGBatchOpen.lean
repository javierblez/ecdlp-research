import Mathlib.Tactic

namespace ECDLP.R275

/-- Random linear batching of two KZG polynomial opening commitments at shared point `z`. -/
theorem kzg_batch_open {G : Type*} [AddCommGroup G]
    (P C1 C2 W1 W2 : G) (y1 y2 s z r : ℤ)
    (h1 : C1 - y1 • P = (s - z) • W1)
    (h2 : C2 - y2 • P = (s - z) • W2) :
    (C1 + r • C2) - (y1 + r * y2) • P = (s - z) • (W1 + r • W2) := by
  have h2r : r • (C2 - y2 • P) = r • ((s - z) • W2) := congrArg (r • ·) h2
  rw [smul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm r (s - z), mul_zsmul] at h2r
  rw [smul_add, ← h1, ← mul_zsmul, ← h2r, add_zsmul, mul_zsmul]
  abel

end ECDLP.R275
