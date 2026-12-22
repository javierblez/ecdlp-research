import Mathlib.Tactic

namespace ECDLP.R276

/-- Threshold 2-of-n OPRF partial-evaluation Lagrange aggregation:
    if `k = l1 * k1 + l2 * k2`, then `l1 • (k1 • H) + l2 • (k2 • H) = k • H`. -/
theorem oprf_threshold_combine {G : Type*} [AddCommGroup G]
    (H : G) (k k1 k2 l1 l2 : ℤ)
    (hk : k = l1 * k1 + l2 * k2) :
    l1 • (k1 • H) + l2 • (k2 • H) = k • H := by
  rw [hk, add_zsmul, ← mul_zsmul, ← mul_zsmul]

end ECDLP.R276
