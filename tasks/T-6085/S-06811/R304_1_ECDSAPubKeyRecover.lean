import Mathlib.Tactic

namespace ECDLP.R304

/-- Exact ECDSA public-key recovery equation `Q = r^{-1} • (s • R - z • G0)` modulo group order `n`. -/
theorem ecdsa_pubkey_recover {G : Type*} [AddCommGroup G]
    (G0 R Q : G) (k d r rinv s z m t n : ℤ)
    (hR : R = k • G0) (hQ : Q = d • G0) (hn : n • G0 = 0)
    (hsk : s * k = z + r * d + m * n) (hrinv : r * rinv = 1 + t * n) :
    rinv • (s • R - z • G0) = Q := by
  rw [hR, ← mul_zsmul, sub_eq_add_neg, ← sub_zsmul, ← mul_zsmul]
  have h1 : rinv * (s * k - z) = d + (rinv * m + t * d) * n := by
    linear_combination rinv * hsk + d * hrinv
  rw [h1, add_zsmul, mul_zsmul, hn, smul_zero, add_zero, hQ]

end ECDLP.R304
