import Mathlib.Tactic

namespace ECDLP.R276

/-- OPRF blinding/unblinding correctness:
    if `r * r_inv = 1 + q * n` and `n • H = 0`, then `r_inv • (k • (r • H)) = k • H`. -/
theorem oprf_unblind_correct {G : Type*} [AddCommGroup G]
    (H : G) (k r r_inv q n : ℤ)
    (hinv : r * r_inv = 1 + q * n)
    (hord : n • H = 0) :
    r_inv • (k • (r • H)) = k • H := by
  rw [← mul_zsmul, ← mul_zsmul]
  have h1 : r_inv * k * r = k + (k * q) * n := by linear_combination k * hinv
  rw [h1, add_zsmul, mul_zsmul, hord, smul_zero, add_zero]

end ECDLP.R276
