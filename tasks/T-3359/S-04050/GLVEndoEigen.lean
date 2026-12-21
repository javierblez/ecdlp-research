import Mathlib.Tactic

/-!
# GLV Endomorphisms on `j = 1728` and `j = 0` Curves: Exact Preservation and Eigenvalues (D-06)

Original Lean 4 + Mathlib formalization of the two canonical Gallant-Lambert-Vanstone
(GLV) efficiently computable endomorphisms on short Weierstrass elliptic curves:

1. `glv_j1728_preserves_curve`: on `E : y^2 = x^3 + a * x` (`j = 1728`) with
   `i^2 = -1`, `φ(x, y) = (-x, i * y)` lands on `E`.
2. `glv_j1728_phi_sq_neg`: applying `φ` twice yields `φ(φ(x, y)) = (x, -y) = -P`.
3. `glv_j1728_eigenvalue_order4`: if `λ^2 + 1 = 0` in any `CommRing R`, then `λ^4 = 1`.
4. `glv_j0_preserves_curve`: on `E : y^2 = x^3 + b` (`j = 0`) with `ω^2 + ω + 1 = 0`,
   `ω^3 = 1` and `ψ(x, y) = (ω * x, y)` lands on `E`.
5. `glv_j0_psi_cube_id`: applying `ψ` three times yields `ψ(ψ(ψ(x, y))) = (x, y)`.
6. `glv_j0_eigenvalue_relations`: if `λ^2 + λ + 1 = 0` in any `CommRing R`, then
   `λ^3 = 1` and `(λ + 1)^2 = λ` (characteristic-polynomial root identities driving
   `±λ` and `±λ^2` orbit symmetries in `G_6` Pollard rho!).
-/

namespace GLVEndoEigen

/-- **1. `j = 1728` endomorphism `φ(x, y) = (-x, i*y)` preserves `y^2 = x^3 + a*x`**. -/
theorem glv_j1728_preserves_curve {R : Type*} [CommRing R]
    {a i x y : R} (hi : i ^ 2 = -1) (hc : y ^ 2 = x ^ 3 + a * x) :
    (i * y) ^ 2 = (-x) ^ 3 + a * (-x) := by
  calc (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
    _ = (-1) * (x ^ 3 + a * x) := by rw [hi, hc]
    _ = (-x) ^ 3 + a * (-x) := by ring

/-- **2. `φ ∘ φ = -id`** on `j = 1728`. -/
theorem glv_j1728_phi_sq_neg {R : Type*} [CommRing R]
    {i : R} (hi : i ^ 2 = -1) (x y : R) :
    (-(-x), i * (i * y)) = (x, -y) := by
  ext
  · ring
  · calc i * (i * y) = i ^ 2 * y := by ring
      _ = -y := by rw [hi]; ring

/-- **3. Eigenvalue order law for `j = 1728`**: `λ^2 + 1 = 0 → λ^4 = 1`. -/
theorem glv_j1728_eigenvalue_order4 {R : Type*} [CommRing R]
    {lam : R} (hlam : lam ^ 2 + 1 = 0) :
    lam ^ 4 = 1 := by
  have hsq : lam ^ 2 = -1 := eq_neg_of_add_eq_zero_left hlam
  calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hsq]
    _ = 1 := by ring

/-- **4. `j = 0` endomorphism `ψ(x, y) = (ω*x, y)` preserves `y^2 = x^3 + b`**. -/
theorem glv_j0_preserves_curve {R : Type*} [CommRing R]
    {b ω x y : R} (hω : ω ^ 2 + ω + 1 = 0) (hc : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (ω * x) ^ 3 + b := by
  have hcube : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hω
  calc y ^ 2 = x ^ 3 + b := hc
    _ = ω ^ 3 * x ^ 3 + b := by rw [hcube, one_mul]
    _ = (ω * x) ^ 3 + b := by ring

/-- **5. `ψ ∘ ψ ∘ ψ = id`** on `j = 0`. -/
theorem glv_j0_psi_cube_id {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    (ω * (ω * (ω * x)), y) = (x, y) := by
  have hcube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  ext
  · calc ω * (ω * (ω * x)) = ω ^ 3 * x := by ring
      _ = x := by rw [hcube, one_mul]
  · rfl

/-- **6. Characteristic polynomial root identities for `j = 0`**. -/
theorem glv_j0_eigenvalue_relations {R : Type*} [CommRing R]
    {lam : R} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 ∧ (lam + 1) ^ 2 = lam := by
  constructor
  · linear_combination (lam - 1) * hlam
  · linear_combination hlam

end GLVEndoEigen
