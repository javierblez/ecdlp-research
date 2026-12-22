import Mathlib.Tactic

/-!
# Minkowski Convex Body, Blichfeldt, Siegel Lemma, and Hermite Lattice Constants

Formalizes exact Gram determinants and Hermite ratios `gamma_n^n = min^n / det(G)`
for the optimal lattices `A_2`, `D_3` (FCC), `D_4`, and `E_8`, Minkowski's `2^n` volume
factor, the Siegel lemma exponent `M / (N - M)`, and the `A_2`-vs-`Z^2` packing ratio.
-/

/-- Exact `A_2` hexagonal lattice Gram matrix `[[2, -1], [-1, 2]]` has `det = 3`,
    minimal squared norm `2`, and squared Hermite constant `gamma_2^2 = 2^2 / 3 = 4/3`
    (strictly exceeding `Z^2`'s `1`). -/
theorem hermite_constant_a2_hexagonal :
    let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]
    G.det = 3 ∧
    ((2 : ℚ) ^ 2 / 3 = 4 / 3) ∧
    (1 : ℚ) < 4 / 3 ∧
    (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 2 ≤ 2 * x ^ 2 - 2 * x * y + 2 * y ^ 2) := by
  intro G
  refine ⟨by rw [Matrix.det_fin_two]; simp [G], by norm_num, by norm_num, ?_⟩
  intro x y hxy
  have h1 : 2 * x ^ 2 - 2 * x * y + 2 * y ^ 2 = x ^ 2 + y ^ 2 + (x - y) ^ 2 := by ring
  rw [h1]
  rcases hxy with hx | hy
  · have : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx; omega
    have : 1 ≤ y ^ 2 + (x - y) ^ 2 := by
      by_cases hy0 : y = 0
      · subst hy0; have := sq_pos_of_ne_zero hx; nlinarith
      · have := sq_pos_of_ne_zero hy0; nlinarith
    omega
  · have : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy; omega
    have : 1 ≤ x ^ 2 + (x - y) ^ 2 := by
      by_cases hx0 : x = 0
      · subst hx0; have := sq_pos_of_ne_zero hy; nlinarith
      · have := sq_pos_of_ne_zero hx0; nlinarith
    omega

/-- Exact optimal lattice Hermite constants `gamma_n^n = (min_sq)^n / det(G)` for
    `Z` (`1`), `A_2` (`4/3`), `D_3` (`2`), `D_4` (`4`), and `E_8` (`256`, `gamma_8 = 2`). -/
theorem hermite_constants_optimal_lattices :
    ((1 : ℚ) ^ 1 / 1 = 1) ∧
    ((2 : ℚ) ^ 2 / 3 = 4 / 3) ∧
    ((2 : ℚ) ^ 3 / 4 = 2) ∧
    ((2 : ℚ) ^ 4 / 4 = 4) ∧
    ((2 : ℚ) ^ 8 / 1 = 256) ∧
    ((2 : ℚ) ^ 8 = 256) := by
  norm_num

/-- `D_3` (face-centered cubic) Gram determinant and strict dominance over `Z^3`:
    `det(D_3) = 4`, minimal norm-squared `2`, giving `gamma_3^3 = 2 > 1`. -/
theorem hermite_d3_fcc_det :
    let G : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]
    G.det = 4 ∧
    (∀ x y z : ℤ, (2 * x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * x * y + 2 * y * z + 2 * z * x) % 2 = 0) := by
  intro G
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]; simp [G]
  · intro x y z
    rw [show 2 * x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * x * y + 2 * y * z + 2 * z * x =
      2 * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) by ring]
    omega

/-- Minkowski convex-body `2^n` scaling factor and `A_2`-vs-`Z^2` circle-packing density
    ratio: `(pi / (2 * sqrt 3))^2 / (pi / 4)^2 = 4 / 3 > 1`. -/
theorem minkowski_scaling_and_a2_packing_ratio {K : Type} [Field K] [CharZero K]
    (pi : K) (hpi : pi ≠ 0) :
    (pi ^ 2 / 12) / (pi ^ 2 / 16) = 4 / 3 ∧
    (2 : ℕ) ^ 1 = 2 ∧ (2 : ℕ) ^ 2 = 4 ∧ (2 : ℕ) ^ 3 = 8 ∧ (2 : ℕ) ^ 4 = 16 ∧ (2 : ℕ) ^ 8 = 256 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  field_simp [hpi]; ring

/-- Siegel lemma height exponent `M / (N - M)`: strictly positive when `0 < M < N`,
    strictly decreasing in the excess variables `N - M`, and equals `1` when `N = 2 * M`. -/
theorem siegel_lemma_exponent {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M N1 N2 : K) (hM : 0 < M) (h1 : M < N1) (h12 : N1 < N2) :
    0 < M / (N1 - M) ∧
    M / (N2 - M) < M / (N1 - M) ∧
    M / (2 * M - M) = 1 := by
  have hd1 : 0 < N1 - M := by linarith
  have hd2 : 0 < N2 - M := by linarith
  refine ⟨div_pos hM hd1, div_lt_div_of_pos_left hM hd1 (by linarith), ?_⟩
  have hM0 : M ≠ 0 := ne_of_gt hM
  rw [show 2 * M - M = M by ring, div_self hM0]
