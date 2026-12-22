import Mathlib.Tactic

namespace ECDLP.R256

/-- Bilinear scalar product rule in a multiplicative target group M:
    if `e` is linear in both arguments, then `e (a • P) (b • R) = (e P R) ^ (a * b)`. -/
theorem mov_bilinear_product {G : Type*} [AddCommGroup G] {M : Type*} [CommGroup M]
    (e : G → G → M) (P R : G) (a b : ℤ)
    (hL : ∀ (m : ℤ) (X Y : G), e (m • X) Y = (e X Y) ^ m)
    (hR : ∀ (m : ℤ) (X Y : G), e X (m • Y) = (e X Y) ^ m) :
    e (a • P) (b • R) = (e P R) ^ (a * b) := by
  rw [hL, hR, ← zpow_mul, mul_comm]

end ECDLP.R256
