import Mathlib.Tactic

namespace ECDLP.R282

/-- FROST binding-factor commitment aggregation `(D1 + rho1 • E1) + (D2 + rho2 • E2)`. -/
theorem frost_bind_commit {G : Type*} [AddCommGroup G]
    (P D1 E1 D2 E2 : G) (d1 e1 d2 e2 rho1 rho2 : ℤ)
    (hD1 : D1 = d1 • P) (hE1 : E1 = e1 • P)
    (hD2 : D2 = d2 • P) (hE2 : E2 = e2 • P) :
    (D1 + rho1 • E1) + (D2 + rho2 • E2) = ((d1 + rho1 * e1) + (d2 + rho2 * e2)) • P := by
  subst hD1 hE1 hD2 hE2
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]

end ECDLP.R282
