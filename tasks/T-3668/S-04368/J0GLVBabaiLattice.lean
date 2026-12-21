import Mathlib.Tactic

/-!
# Explicit `j = 0` Eisenstein GLV Short-Vector Basis `(a, b), (-b, a - b)` (D-06)

Original Lean 4 + Mathlib formalization of the exact closed-form GLV short
basis for prime-order `j = 0` curves `r = a^2 - a*b + b^2` (`T-0104`):

1. `glv_j0_basis_det`: the vectors `v1 = (a, b)` and `v2 = (-b, a - b)` have
   exact determinant `det(v1, v2) = a^2 - a*b + b^2 = r` (NO LLL search needed!).
2. `glv_j0_basis_equal_norm`: both vectors have IDENTICAL Eisenstein norm
   `q(v1) = q(v2) = r` where `q(x, y) = x^2 - x*y + y^2`.
3. `glv_j0_basis_in_kernel`: if `r ∣ a + b * λ` and `r ∣ λ^2 + λ + 1`, then
   `v2 = (-b, a - b)` AUTOMATICALLY satisfies `r ∣ -b + (a - b) * λ`!
4. `glv_j0_babai_exact_id`: for any `k, c1, c2 : ℤ`, setting
   `k1 = k - c1 * a + c2 * b`, `k2 = -(c1 * b + c2 * (a - b))` preserves
   `r ∣ k - (k1 + k2 * λ)` identically!
5. `glv_j0_det_cramer_formula`: exact Cramer denominators `((a - b)*k, b*k)`
   satisfy `((a - b)*k)*a - (b*k)*(-b) = r*k` and `((a - b)*k)*b + (b*k)*(-(a - b)) = 0`.
6. `glv_j0_half_bit_bound`: for any `a, b : ℤ` with `a^2 - a*b + b^2 = r`,
   `3*a^2 ≤ 4*r`, `3*b^2 ≤ 4*r`, and `3*(a - b)^2 ≤ 4*r`!
-/

namespace J0GLVBabaiLattice

/-- **1. Closed-form determinant** `det((a, b), (-b, a - b)) = a^2 - a*b + b^2`. -/
theorem glv_j0_basis_det {R : Type*} [CommRing R] (a b : R) :
    a * (a - b) - b * (-b) = a ^ 2 - a * b + b ^ 2 := by
  ring

/-- **2. Equal Eisenstein norm** `q(a, b) = q(-b, a - b) = a^2 - a*b + b^2`. -/
theorem glv_j0_basis_equal_norm {R : Type*} [CommRing R] (a b : R) :
    let q := fun x y : R => x ^ 2 - x * y + y ^ 2
    q (-b) (a - b) = q a b := by
  dsimp only; ring

/-- **3. Automatic GLV kernel closure** under rotation by `ω`:
`r ∣ a + b*λ ∧ r ∣ λ^2 + λ + 1 ⇒ r ∣ -b + (a - b)*λ`. -/
theorem glv_j0_basis_in_kernel {R : Type*} [CommRing R] {r a b lam : R}
    (hv1 : r ∣ a + b * lam) (hlam : r ∣ lam ^ 2 + lam + 1) :
    r ∣ -b + (a - b) * lam := by
  have hid : -b + (a - b) * lam = lam * (a + b * lam) - b * (lam ^ 2 + lam + 1) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hv1 lam) (dvd_mul_of_dvd_right hlam b)

/-- **4. Exact coset preservation** for closed-form `j = 0` GLV rounding. -/
theorem glv_j0_babai_exact_id {r a b lam k c1 c2 : ℤ}
    (hv1 : r ∣ a + b * lam) (hlam : r ∣ lam ^ 2 + lam + 1) :
    let k1 := k - c1 * a + c2 * b
    let k2 := -(c1 * b + c2 * (a - b))
    r ∣ k - (k1 + k2 * lam) := by
  dsimp only
  have hv2 := glv_j0_basis_in_kernel hv1 hlam
  have hid : k - (k - c1 * a + c2 * b + -(c1 * b + c2 * (a - b)) * lam) =
      c1 * (a + b * lam) + c2 * (-b + (a - b) * lam) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hv1 c1) (dvd_mul_of_dvd_right hv2 c2)

/-- **5. Exact Cramer identity** for the Eisenstein GLV basis. -/
theorem glv_j0_det_cramer_formula {R : Type*} [CommRing R] (a b k : R) :
    let r := a ^ 2 - a * b + b ^ 2
    ((a - b) * k) * a - (b * k) * (-b) = r * k ∧
      ((a - b) * k) * b + (b * k) * (-(a - b)) = 0 := by
  dsimp only
  constructor <;> ring

/-- **6. Sharp `√(4r/3)` coordinate bound** for Eisenstein short-vector coordinates. -/
theorem glv_j0_half_bit_bound {a b r : ℤ} (h : a ^ 2 - a * b + b ^ 2 = r) :
    3 * a ^ 2 ≤ 4 * r ∧ 3 * b ^ 2 ≤ 4 * r ∧ 3 * (a - b) ^ 2 ≤ 4 * r := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (a - 2 * b)]
  · nlinarith [sq_nonneg (2 * a - b)]
  · nlinarith [sq_nonneg (a + b)]

end J0GLVBabaiLattice
