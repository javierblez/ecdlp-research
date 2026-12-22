import Mathlib.Tactic

namespace ECDLP.R278

/-- Randomized dual-base LSAG ring verification batching:
    combining `s • P + c • Q = L` and `s • H + c • I = R` with randomizer `a` yields
    `s • (P + a • H) + c • (Q + a • I) = L + a • R`. -/
theorem lsag_batch_verify {G : Type*} [AddCommGroup G]
    (P H Q I L R : G) (s c a : ℤ)
    (hL : s • P + c • Q = L)
    (hR : s • H + c • I = R) :
    s • (P + a • H) + c • (Q + a • I) = L + a • R := by
  rw [smul_add, smul_add, ← hL, ← hR, smul_add,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm s a, mul_comm c a]
  abel

end ECDLP.R278
