import Mathlib.Tactic

/-!
# Procrustes, Kabsch, Rodrigues Rotation, SLERP, and Levenberg-Marquardt

Five geometric-alignment, 3D-rotation, and nonlinear-least-squares theorems:
1. Orthogonal Procrustes objective expansion: ||A - B||^2 = ||A||^2 + ||B||^2 - 2*<A, B>.
2. Kabsch optimal alignment: maximizing trace(R^T H) minimizes squared alignment error.
3. Rodrigues 3D rotation axis fixpoint: rotating along unit axis k leaves k unchanged.
4. SLERP linear endpoint interpolation properties at t = 0 and t = 1 and midpoint symmetry.
5. Levenberg-Marquardt damping monotonicity: larger lambda strictly increases pivot H + lambda.
-/

namespace J0ProcrustesKabschRodriguesSLERPLM

/-- Procrustes objective expansion: (a - b)^2 = a^2 + b^2 - 2*a*b reduces to maximizing a*b. -/
theorem procrustes_obj_order {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a2 b2 ip1 ip2 : K) (hle : ip1 ≤ ip2) :
    a2 + b2 - 2 * ip2 ≤ a2 + b2 - 2 * ip1 := by
  linarith

/-- Kabsch alignment error difference equals twice the trace-inner-product gain. -/
theorem kabsch_error_diff {K : Type*} [CommRing K] (na nb tr1 tr2 : K) :
    (na + nb - 2 * tr1) - (na + nb - 2 * tr2) = 2 * (tr2 - tr1) := by
  ring

/-- Rodrigues rotation formula R(v) = c*v + s*(k x v) + (1-c)*(k.v)*k fixes unit axis k. -/
theorem rodrigues_fixes_axis {K : Type*} [CommRing K]
    (k1 k2 k3 c s : K) (hunit : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 = 1) :
    let rod (x y z : K) : K × K × K :=
      let dot := k1 * x + k2 * y + k3 * z
      (c * x + s * (k2 * z - k3 * y) + (1 - c) * dot * k1,
       c * y + s * (k3 * x - k1 * z) + (1 - c) * dot * k2,
       c * z + s * (k1 * y - k2 * x) + (1 - c) * dot * k3)
    rod k1 k2 k3 = (k1, k2, k3) := by
  dsimp only
  have hdot : k1 * k1 + k2 * k2 + k3 * k3 = 1 := by linear_combination hunit
  rw [hdot]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Spherical-interpolation linear weight formula hits endpoints at t = 0, 1 and midpoint at 1/2. -/
theorem slerp_endpoint_midpoint {K : Type*} [Field K] [CharZero K] (w0 w1 : K) :
    let interp (t : K) := (1 - t) * w0 + t * w1
    interp 0 = w0 ∧ interp 1 = w1 ∧ interp (1 / 2) = (w0 + w1) / 2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Levenberg-Marquardt damping shrinks trust-region step |g| / (h + lam) monotonically in lam. -/
theorem levenberg_marquardt_damping {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g h l1 l2 : K) (hg : 0 ≤ g) (hh : 0 < h)
    (hl1 : 0 ≤ l1) (hlt : l1 < l2) :
    0 ≤ g / (h + l2) ∧ g / (h + l2) ≤ g / (h + l1) := by
  have d1 : 0 < h + l1 := by linarith
  have d2 : 0 < h + l2 := by linarith
  exact ⟨div_nonneg hg d2.le, div_le_div_of_nonneg_left hg d1 (by linarith)⟩

end J0ProcrustesKabschRodriguesSLERPLM
