import Mathlib.Tactic.Ring

namespace B15F_1

def fp2Mul {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp2Norm {R : Type*} [CommRing R] (a : R × R) : R :=
  a.1 ^ 2 + a.2 ^ 2

/-- Norm-power transfer in `F_{p^2} = R[u]/(u^2 + 1)`: `N(z^2) = N(z)^2` and `N(z^3) = N(z)^3`. -/
theorem fp2Norm_sq_and_cube {R : Type*} [CommRing R] (z : R × R) :
    fp2Norm (fp2Mul z z) = (fp2Norm z) ^ 2 ∧
    fp2Norm (fp2Mul z (fp2Mul z z)) = (fp2Norm z) ^ 3 := by
  rcases z with ⟨a, b⟩
  unfold fp2Norm fp2Mul
  exact ⟨by ring, by ring⟩

/-- Non-square and non-cube transfer for `F_{p^12} = F_{p^2}[w]/(w^6 - ξ)` tower construction:
    if `N(ξ)` has no square root (resp. cube root) in `R`, then `ξ` has no square root (resp.
    cube root) in `R[u]/(u^2 + 1)` (e.g. `N(1+u) = 2` on BLS12-381, `N(9+u) = 82` on BN254). -/
theorem fp2_non_square_and_non_cube_of_norm {R : Type*} [CommRing R] (xi : R × R) :
    ((∀ r : R, r ^ 2 ≠ fp2Norm xi) → ∀ z : R × R, fp2Mul z z ≠ xi) ∧
    ((∀ r : R, r ^ 3 ≠ fp2Norm xi) → ∀ z : R × R, fp2Mul z (fp2Mul z z) ≠ xi) := by
  constructor
  · intro hns z hz
    apply hns (fp2Norm z)
    rw [← (fp2Norm_sq_and_cube z).1, hz]
  · intro hnc z hz
    apply hnc (fp2Norm z)
    rw [← (fp2Norm_sq_and_cube z).2, hz]

end B15F_1
