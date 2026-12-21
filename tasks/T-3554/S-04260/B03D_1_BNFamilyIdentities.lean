import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B03D_1

def bn_p (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bn_t (u : ℤ) : ℤ := 6 * u ^ 2 + 1
def bn_r (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Exact cofactor-1 group order for Barreto-Naehrig curves: `p(u) + 1 - t(u) = r(u)`. -/
theorem bn_cofactor_one_order (u : ℤ) :
    bn_p u + 1 - bn_t u = bn_r u := by
  unfold bn_p bn_t bn_r
  ring

/-- Exact `D = 3` (`j = 0`) CM discriminant identity for BN curves:
    `4 * p(u) - t(u)^2 = 3 * (6*u^2 + 4*u + 1)^2`. -/
theorem bn_cm_discriminant_D3 (u : ℤ) :
    4 * bn_p u - (bn_t u) ^ 2 = 3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 := by
  unfold bn_p bn_t
  ring

/-- Exact symmetric factorization of `Φ_12(6*u^2)`: `(6*u^2)^4 - (6*u^2)^2 + 1 = r(u) * r(-u)`. -/
theorem bn_phi12_symm_factor (u : ℤ) :
    (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 = bn_r u * bn_r (-u) := by
  unfold bn_r
  ring

/-- Exact embedding degree `k = 12` divisibility: `r(u) ∣ p(u)^4 - p(u)^2 + 1`. -/
theorem bn_embedding_deg_12 (u : ℤ) :
    bn_r u ∣ (bn_p u) ^ 4 - (bn_p u) ^ 2 + 1 := by
  have hp : bn_p u = bn_r u + 6 * u ^ 2 := by unfold bn_p bn_r; ring
  have hfac := bn_phi12_symm_factor u
  set r := bn_r u
  set s := 6 * u ^ 2
  refine ⟨r ^ 3 + 4 * r ^ 2 * s + 6 * r * s ^ 2 + 4 * s ^ 3 - r - 2 * s + bn_r (-u), ?_⟩
  rw [hp]
  have h1 : (r + s) ^ 4 - (r + s) ^ 2 + 1 =
      r * (r ^ 3 + 4 * r ^ 2 * s + 6 * r * s ^ 2 + 4 * s ^ 3 - r - 2 * s) + (s ^ 4 - s ^ 2 + 1) := by
    ring
  rw [h1]
  have h2 : s ^ 4 - s ^ 2 + 1 = r * bn_r (-u) := hfac
  rw [h2]
  ring

end B03D_1
