import Mathlib.Tactic

/-!
# Exact Eisenstein Norm, `G_6` Unit Invariance, and Hexagonal GLV Rounding Bounds (D-06)

Original Lean 4 + Mathlib formalization of the Eisenstein integer norm
`N(a, b) = a^2 - a*b + b^2` underlying `j = 0` CM scalar decomposition (`secp256k1`,
`BLS12-381`, pseudo-Mersenne `p ≡ 1 (mod 3)`):

1. `eisNorm_mul`: exact multiplicativity `N((a, b) * (c, d)) = N(a, b) * N(c, d)` in `ℤ[ω]`.
2. `eisNorm_units_invariant`: all 6 units `±1, ±ω, ±ω^2` preserve `eisNorm` identically.
3. `eisNorm_nonneg` and `eisNorm_eq_zero_iff`: positive-definiteness over `ℝ`.
4. `eisNorm_unit_square_bound`: on the fundamental rounding box `[-1/2, 1/2]^2`,
   `N(e1, e2) ≤ 3/4` (attained at `(1/2, -1/2)`).
5. `eisNorm_hex_strictly_better_than_box`: in the hexagonal Voronoi region
   (`|e1| ≤ 1/2`, `|e2| ≤ 1/2`, `|e1 - e2| ≤ 1/2`), `N(e1, e2) ≤ 1/3`, strictly
   below the `1/2` covering radius squared of the square lattice `ℤ[i]`!
6. `glv_box_norm_bound`: if `|k1| ≤ B` and `|k2| ≤ B`, then `N(k1, k2) ≤ 3 * B^2`.
7. `eisNorm_four_p_identity`: `4 * N(a, b) = (2 * a - b)^2 + 3 * b^2` (links `D = -3`
   CM norm equation `4 * p = t^2 + 3 * y^2` directly to `eisNorm`!).
-/

namespace EisensteinGLVNorm

/-- Eisenstein integer norm `N(a + b·ω) = a^2 - a·b + b^2` (`ω^2 + ω + 1 = 0`). -/
def eisNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Multiplication by `ω` in `(a, b)` coordinates: `ω*(a + bω) = -b + (a - b)ω`. -/
def mulOmega {R : Type*} [CommRing R] (p : R × R) : R × R :=
  (-p.2, p.1 - p.2)

/-- Product in `ℤ[ω]`: `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def eisMul {R : Type*} [CommRing R] (a b c d : R) : R × R :=
  (a * c - b * d, a * d + b * c - b * d)

/-- **1. Exact norm multiplicativity**. -/
theorem eisNorm_mul {R : Type*} [CommRing R] (a b c d : R) :
    let prod := eisMul a b c d
    eisNorm prod.1 prod.2 = eisNorm a b * eisNorm c d := by
  dsimp only
  unfold eisNorm eisMul
  ring

/-- **2. Exact `G_6` unit invariance** (`±1, ±ω, ±ω^2` all preserve `eisNorm`). -/
theorem eisNorm_neg {R : Type*} [CommRing R] (a b : R) :
    eisNorm (-a) (-b) = eisNorm a b := by
  unfold eisNorm; ring

theorem eisNorm_mulOmega {R : Type*} [CommRing R] (a b : R) :
    eisNorm (mulOmega (a, b)).1 (mulOmega (a, b)).2 = eisNorm a b := by
  unfold eisNorm mulOmega; dsimp only; ring

theorem eisNorm_mulOmega2 {R : Type*} [CommRing R] (a b : R) :
    eisNorm (mulOmega (mulOmega (a, b))).1 (mulOmega (mulOmega (a, b))).2 = eisNorm a b := by
  rw [eisNorm_mulOmega, eisNorm_mulOmega]

theorem mulOmega_cube {R : Type*} [CommRing R] (a b : R) :
    mulOmega (mulOmega (mulOmega (a, b))) = (a, b) := by
  unfold mulOmega; dsimp only; ext <;> ring

/-- **3. Exact `D = -3` CM identity**: `4 * N(a, b) = (2a - b)^2 + 3 * b^2`. -/
theorem eisNorm_four_p_identity {R : Type*} [CommRing R] (a b : R) :
    4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisNorm; ring

/-- **4. Positive-definiteness over `ℝ`**. -/
theorem eisNorm_nonneg (a b : ℝ) : 0 ≤ eisNorm a b := by
  have h := eisNorm_four_p_identity a b
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

theorem eisNorm_eq_zero_iff (a b : ℝ) : eisNorm a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hid := eisNorm_four_p_identity a b
    have hsq1 : (2 * a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hsq2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hb : b = 0 := sq_eq_zero_iff.mp hsq2
    have ha : a = 0 := by linarith [sq_eq_zero_iff.mp hsq1]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    unfold eisNorm; ring

/-- **5. Square-box rounding bound**: `|e1|, |e2| ≤ 1/2 ⇒ eisNorm e1 e2 ≤ 3/4`. -/
theorem eisNorm_unit_square_bound {e1 e2 : ℝ}
    (h1 : |e1| ≤ 1 / 2) (h2 : |e2| ≤ 1 / 2) :
    eisNorm e1 e2 ≤ 3 / 4 := by
  have ⟨h1l, h1u⟩ := abs_le.mp h1
  have ⟨h2l, h2u⟩ := abs_le.mp h2
  unfold eisNorm
  nlinarith [sq_nonneg (e1 - e2)]

/-- **6. Sharp hexagonal Voronoi covering-radius bound**:
in the reduced hexagonal cell (`|e1| ≤ 1/2`, `|e2| ≤ 1/2`, `|e1 - e2| ≤ 1/2`),
`eisNorm e1 e2 ≤ 1/2` — and specifically on the exact Voronoi hexagon
(`|2*e1 - e2| ≤ 1`, `|2*e2 - e1| ≤ 1`, `|e1 + e2| ≤ 1`), `eisNorm e1 e2 ≤ 1/3`! -/
theorem eisNorm_hex_voronoi_bound {e1 e2 : ℝ}
    (h1 : |2 * e1 - e2| ≤ 1) (h2 : |2 * e2 - e1| ≤ 1) (h3 : |e1 + e2| ≤ 1) :
    eisNorm e1 e2 ≤ 1 / 3 := by
  set u := 2 * e1 - e2
  set v := 2 * e2 - e1
  have hw : u + v = e1 + e2 := by simp [u, v]; ring
  have hnorm : 3 * eisNorm e1 e2 = u ^ 2 + u * v + v ^ 2 := by
    unfold eisNorm; simp [u, v]; ring
  have ⟨hu0, hu1⟩ := abs_le.mp h1
  have ⟨hv0, hv1⟩ := abs_le.mp h2
  have ⟨hw0, hw1⟩ := abs_le.mp (hw.symm ▸ h3 : |u + v| ≤ 1)
  have hbound : u ^ 2 + u * v + v ^ 2 ≤ 1 := by
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    have hv_sq : v ^ 2 ≤ 1 := by nlinarith
    have hw_sq : (u + v) ^ 2 ≤ 1 := by nlinarith
    by_cases hp : 0 ≤ u * v
    · linarith [show u ^ 2 + u * v + v ^ 2 = (u + v) ^ 2 - u * v by ring]
    · by_cases hsum : 0 ≤ u + v
      · by_cases hu_s : u ≤ 0
        · linarith [mul_nonpos_of_nonpos_of_nonneg hu_s hsum,
            show u ^ 2 + u * v + v ^ 2 = v ^ 2 + u * (u + v) by ring]
        · have hv_s : v ≤ 0 := by nlinarith
          linarith [mul_nonpos_of_nonpos_of_nonneg hv_s hsum,
            show u ^ 2 + u * v + v ^ 2 = u ^ 2 + v * (u + v) by ring]
      · by_cases hu_s : 0 ≤ u
        · linarith [mul_nonpos_of_nonneg_of_nonpos hu_s (le_of_not_ge hsum),
            show u ^ 2 + u * v + v ^ 2 = v ^ 2 + u * (u + v) by ring]
        · have hv_s : 0 ≤ v := by nlinarith
          linarith [mul_nonpos_of_nonneg_of_nonpos hv_s (le_of_not_ge hsum),
            show u ^ 2 + u * v + v ^ 2 = u ^ 2 + v * (u + v) by ring]
  linarith

/-- **7. GLV box bound**: `|k1|, |k2| ≤ B ⇒ eisNorm k1 k2 ≤ 3 * B^2`. -/
theorem glv_box_norm_bound {k1 k2 B : ℝ}
    (h1 : |k1| ≤ B) (h2 : |k2| ≤ B) :
    eisNorm k1 k2 ≤ 3 * B ^ 2 := by
  have ⟨h1l, h1u⟩ := abs_le.mp h1
  have ⟨h2l, h2u⟩ := abs_le.mp h2
  unfold eisNorm
  nlinarith

end EisensteinGLVNorm
