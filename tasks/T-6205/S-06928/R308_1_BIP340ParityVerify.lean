import Mathlib.Tactic

namespace ECDLP.R308

/-- BIP-340 x-only parity normalization: negating odd-`y` `(d, k)` satisfies both `s•G0 = (-R) + e•(-P)` and `(-s)•G0 = R + e•P`. -/
theorem bip340_parity_verify {G : Type*} [AddCommGroup G]
    (G0 P R : G) (d k e s : ℤ)
    (hP : P = d • G0) (hR : R = k • G0) (hs : s = (-k) + e * (-d)) :
    (s • G0 = (-R) + e • (-P)) ∧ ((-s) • G0 = R + e • P) := by
  subst hP hR hs
  constructor
  · rw [smul_neg, ← neg_zsmul, ← mul_zsmul, ← neg_zsmul, ← add_zsmul]
    congr 1; ring
  · rw [← mul_zsmul, ← add_zsmul]
    congr 1; ring

end ECDLP.R308
