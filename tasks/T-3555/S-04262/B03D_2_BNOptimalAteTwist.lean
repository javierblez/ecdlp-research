import Mathlib.Tactic.Ring

namespace B03D_2

def bn_p (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bn_r (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Exact polynomial identity for Vercauteren's BN Optimal Ate short vector `(6u + 2, 1, -1, 1)`
    evaluated at `p ≡ 6*u^2 (mod r)`: `(6u + 2) + 6u^2 - (6u^2)^2 + (6u^2)^3 = (6u^2 - 6u + 2) * r(u)`. -/
theorem bn_optimal_ate_core_poly (u : ℤ) :
    (6 * u + 2) + 6 * u ^ 2 - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 =
      (6 * u ^ 2 - 6 * u + 2) * bn_r u := by
  unfold bn_r
  ring

/-- Vercauteren's BN Optimal Ate loop theorem: `r(u) ∣ (6u + 2) + p(u) - p(u)^2 + p(u)^3`. -/
theorem bn_optimal_ate_div (u : ℤ) :
    bn_r u ∣ (6 * u + 2) + bn_p u - (bn_p u) ^ 2 + (bn_p u) ^ 3 := by
  have hp : bn_p u = bn_r u + 6 * u ^ 2 := by unfold bn_p bn_r; ring
  have hcore := bn_optimal_ate_core_poly u
  set r := bn_r u
  set s := 6 * u ^ 2
  refine ⟨1 - r - 2 * s + r ^ 2 + 3 * r * s + 3 * s ^ 2 + (6 * u ^ 2 - 6 * u + 2), ?_⟩
  rw [hp]
  have h1 : (6 * u + 2) + (r + s) - (r + s) ^ 2 + (r + s) ^ 3 =
      r * (1 - r - 2 * s + r ^ 2 + 3 * r * s + 3 * s ^ 2) + ((6 * u + 2) + s - s ^ 2 + s ^ 3) := by
    ring
  rw [h1]
  have h2 : (6 * u + 2) + s - s ^ 2 + s ^ 3 = (6 * u ^ 2 - 6 * u + 2) * r := hcore
  rw [h2]
  ring

/-- Universal `F_{p^2}` Frobenius group-order factorization:
    `#E(F_{p^2}) = p^2 + 1 - (t^2 - 2p) = (p + 1 - t) * (p + 1 + t) = #E(F_p) * #E'(F_p)`. -/
theorem frobenius_fp2_order_factor {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

end B03D_2
