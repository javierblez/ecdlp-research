import Mathlib.Tactic

namespace ECDLP.R256

/-- Multiplicative target-group collision relation for MOV-transferred DLP:
    if `h = g ^ k` and `g ^ a1 * h ^ b1 = g ^ a2 * h ^ b2`,
    then `g ^ ((a1 - a2) + k * (b1 - b2)) = 1`. -/
theorem mov_collision_exponent {M : Type*} [CommGroup M]
    (g h : M) (k a1 b1 a2 b2 : ℤ)
    (hh : h = g ^ k)
    (hcoll : g ^ a1 * h ^ b1 = g ^ a2 * h ^ b2) :
    g ^ ((a1 - a2) + k * (b1 - b2)) = 1 := by
  rw [hh, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add] at hcoll
  have hdiv : g ^ (a1 + k * b1) * (g ^ (a2 + k * b2))⁻¹ = 1 := by
    rw [hcoll, mul_inv_cancel]
  rw [← zpow_neg, ← zpow_add] at hdiv
  have hexp : a1 + k * b1 + -(a2 + k * b2) = (a1 - a2) + k * (b1 - b2) := by ring
  rwa [hexp] at hdiv

end ECDLP.R256
