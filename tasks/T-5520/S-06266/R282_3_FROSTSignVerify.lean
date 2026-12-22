import Mathlib.Tactic

namespace ECDLP.R282

/-- FROST 2-of-n threshold Schnorr aggregate signature verification equation. -/
theorem frost_sign_verify {G : Type*} [AddCommGroup G]
    (P : G) (d1 e1 d2 e2 rho1 rho2 s1 s2 s l1 l2 c z1 z2 : ℤ)
    (hls : l1 * s1 + l2 * s2 = s)
    (hz1 : z1 = d1 + rho1 * e1 + c * (l1 * s1))
    (hz2 : z2 = d2 + rho2 * e2 + c * (l2 * s2)) :
    (z1 + z2) • P = ((d1 + rho1 * e1) + (d2 + rho2 * e2)) • P + c • (s • P) := by
  rw [hz1, hz2, ← mul_zsmul, ← add_zsmul]
  congr 1
  linear_combination c * hls

end ECDLP.R282
