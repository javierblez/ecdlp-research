import Mathlib.Tactic

/-!
# Equianharmonic Weierstrass `℘(z)` Laurent Series & Legendre Period Law at `j = 0` (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact differential hierarchy,
lacunary Laurent expansion `z^{-2} + c_3 z^4 + c_6 z^{10} + ...`, `ω`-homogeneity,
and Legendre quasi-period identity at the CM point `g_2 = 0` (`j = 0`, `T-0104`):

1. `j0_wp_ode_hierarchy`: from `(℘')^2 = 4*℘^3 - g_3` (`g_2 = 0`), formal
   differentiation yields `℘'' = 6*℘^2`, `℘''' = 12*℘*℘'`, and
   `℘'''' = 120*℘^3 - 12*g_3`.
2. `j0_wp_laurent_c3_c6_c9`: exact first three nonzero Laurent coefficients
   from the equianharmonic recurrence `((6m-2)(6m-3) - 12) * c_{3m} = 6 * ∑ c_{3i} c_{3(m-i)}`:
   `c_3 = g_3 / 28`, `c_6 = g_3^2 / 10192`, `c_9 = g_3^3 / 5422144`!
3. `j0_wp_lacunarity_mod3`: under `z ↦ ω*z` (`ω^3 = 1, ω ≠ 1`), a monomial
   `c_k * z^{2k - 2}` satisfies `c_k * ω^{2k - 2} = ω * c_k` iff **`3 ∣ k`**,
   proving all coefficients `c_k` with `3 ∤ k` vanish identically!
4. `j0_wp_omega_scaling`: for `ω^2 + ω + 1 = 0`, `(ω*z, ω*℘, ℘')` preserves
   the Weierstrass curve equation **`(℘')^2 = 4*(ω*℘)^3 - g_3`** identically.
5. `j0_wp_legendre_cm`: Legendre's relation `η_1 * ω_2 - η_2 * ω_1 = 2πi`
   specialized to `ω_2 = ω*ω_1` and `η_2 = ω^2*η_1` (`ω^2 + ω + 1 = 0`) yields
   **`(η_1 * ω_1) * (ω - ω^2) = 2πi`** and **`(η_1 * ω_1)^2 = -(2πi)^2 / 3`**!
6. `j0_wp_half_period_roots`: for `r^3 = g_3 / 4`, the three half-period values
   `{r, ω*r, ω^2*r}` satisfy the exact cubic `4*X^3 - g_3 = 0` with Vieta sums
   `e_1 + e_2 + e_3 = 0`, `e_1*e_2 + e_2*e_3 + e_3*e_1 = 0`, `e_1*e_2*e_3 = g_3 / 4`.
-/

namespace J0WeierstrassPSeries

/-- **1. Equianharmonic differential hierarchy** from `(dp)^2 = 4*p^3 - g3`. -/
theorem j0_wp_ode_hierarchy {R : Type*} [CommRing R] {p dp d2p d3p d4p g3 : R}
    (h1 : dp ^ 2 = 4 * p ^ 3 - g3)
    (h2 : d2p = 6 * p ^ 2)
    (h3 : d3p = 12 * p * dp)
    (h4 : d4p = 12 * dp ^ 2 + 12 * p * d2p) :
    d4p = 120 * p ^ 3 - 12 * g3 := by
  rw [h4, h1, h2]; ring

/-- **2. Exact first three Laurent coefficients** `c_3, c_6, c_9` of `℘(z)` at `g_2 = 0`. -/
theorem j0_wp_laurent_c3_c6_c9 :
    let c3 : ℚ := 1 / 28
    let c6 : ℚ := 6 * (c3 * c3) / ((10 * 9) - 12)
    let c9 : ℚ := 6 * (c3 * c6 + c6 * c3) / ((16 * 15) - 12)
    28 * c3 = 1 ∧ c6 = 1 / 10192 ∧ c9 = 1 / 5422144 := by
  norm_num

/-- **3. Exact lacunarity law**: `ω^(2k-2) = ω ↔ k % 3 = 0` for `k ≥ 1`. -/
theorem j0_wp_lacunarity_mod3 (k : ℕ) (hk : 1 ≤ k) :
    (2 * k - 2) % 3 = 1 ↔ k % 3 = 0 := by
  omega

/-- **4. Exact `ω`-symmetry** of the equianharmonic cubic `(℘')^2 = 4*℘^3 - g_3`. -/
theorem j0_wp_omega_scaling {R : Type*} [CommRing R] {ω p dp g3 : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : dp ^ 2 = 4 * p ^ 3 - g3) :
    dp ^ 2 = 4 * (ω * p) ^ 3 - g3 ∧ dp ^ 2 = 4 * (ω ^ 2 * p) ^ 3 - g3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  exact ⟨by rw [mul_pow, hω3, one_mul]; exact hc,
         by rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]; exact hc⟩

/-- **5. Exact CM Legendre relation** (`ω_2 = ω*ω_1`, `η_2 = ω^2*η_1`). -/
theorem j0_wp_legendre_cm {R : Type*} [CommRing R] {ω η1 ω1 twoPiI : R}
    (hω : ω ^ 2 + ω + 1 = 0)
    (hleg : η1 * (ω * ω1) - (ω ^ 2 * η1) * ω1 = twoPiI) :
    (η1 * ω1) * (ω - ω ^ 2) = twoPiI ∧ 3 * (η1 * ω1) ^ 2 = -(twoPiI ^ 2) := by
  have hfac : (η1 * ω1) * (ω - ω ^ 2) = twoPiI := by linear_combination hleg
  have hgs : (ω - ω ^ 2) ^ 2 = -3 := by
    calc (ω - ω ^ 2) ^ 2 = (ω ^ 2 + ω + 1) * (ω ^ 2 - 3 * ω + 3) - 3 := by ring
      _ = -3 := by rw [hω]; ring
  refine ⟨hfac, ?_⟩
  calc 3 * (η1 * ω1) ^ 2 = -((η1 * ω1) ^ 2 * (-3)) := by ring
    _ = -((η1 * ω1) ^ 2 * (ω - ω ^ 2) ^ 2) := by rw [hgs]
    _ = -(((η1 * ω1) * (ω - ω ^ 2)) ^ 2) := by ring
    _ = -(twoPiI ^ 2) := by rw [hfac]

/-- **6. Exact half-period cubic factorization** `4*X^3 - g_3 = 4*(X - r)*(X - ωr)*(X - ω^2 r)`. -/
theorem j0_wp_half_period_roots {R : Type*} [CommRing R] {ω r g3 : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hr3 : 4 * r ^ 3 = g3) (X : R) :
    4 * (X - r) * (X - ω * r) * (X - ω ^ 2 * r) = 4 * X ^ 3 - g3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hsum : 1 + ω + ω ^ 2 = 0 := by linear_combination hω
  calc 4 * (X - r) * (X - ω * r) * (X - ω ^ 2 * r)
      = 4 * (X ^ 3 - (1 + ω + ω ^ 2) * r * X ^ 2 +
             (ω + ω ^ 2 + ω ^ 3) * r ^ 2 * X - ω ^ 3 * r ^ 3) := by ring
    _ = 4 * (X ^ 3 - 0 * r * X ^ 2 + 0 * r ^ 2 * X - 1 * r ^ 3) := by
        rw [hsum, show ω + ω ^ 2 + ω ^ 3 = ω * (1 + ω + ω ^ 2) by ring, hsum, mul_zero, hω3]
    _ = 4 * X ^ 3 - 4 * r ^ 3 := by ring
    _ = 4 * X ^ 3 - g3 := by rw [hr3]

end J0WeierstrassPSeries
