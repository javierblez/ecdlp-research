import Mathlib.Tactic

/-!
# Plancherel Theorem, Bochner Positivity, and Riesz-Thorin Interpolation

Formalizes finite discrete Fourier transform Plancherel/Parseval energy conservation
for dimensions `2` and `4` (Hadamard/Walsh-Hadamard transform), Riesz-Thorin
exponent interpolation and sharp geometric-mean norm bound, and Bochner positive
semidefiniteness of trigonometric cosine Toeplitz matrices.
-/

/-- Plancherel / Parseval energy conservation for the `2x2` and `4x4` Walsh-Hadamard
    Fourier transforms: `||H x||^2 = n * ||x||^2` identically over any commutative ring. -/
theorem plancherel_hadamard_2_and_4 {R : Type} [CommRing R] (a b c d : R) :
    ((a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2)) ∧
    ((a + b + c + d) ^ 2 + (a - b + c - d) ^ 2 +
     (a + b - c - d) ^ 2 + (a - b - c + d) ^ 2 =
     4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  constructor <;> ring

/-- Plancherel energy conservation for the `3`-point DFT using a primitive cube root
    of unity `w` (`w^2 + w + 1 = 0`): for `w * w' = 1` and `w + w' = -1`, the squared
    modulus sum equals `3 * (a^2 + b^2 + c^2)`. -/
theorem plancherel_dft3_cube_root {R : Type} [CommRing R] (a b c w w' : R)
    (hprod : w * w' = 1) (hsum : w + w' = -1) :
    (a + b + c) * (a + b + c) +
    (a + w * b + w' * c) * (a + w' * b + w * c) +
    (a + w' * b + w * c) * (a + w * b + w' * c) =
    3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hw2 : w ^ 2 + w' ^ 2 = -1 := by
    linear_combination (w + w' - 1) * hsum - 2 * hprod
  linear_combination 2 * (a * b + a * c) * hsum + 2 * b * c * hw2 + 2 * (b ^ 2 + c ^ 2) * hprod

/-- Riesz-Thorin reciprocal exponent interpolation:
    for `0 <= t <= 1` and `p0, p1` with `u0 = 1/p0, u1 = 1/p1 in [0, 1]`,
    the interpolated reciprocal `u_t = (1 - t) * u0 + t * u1` stays in `[0, 1]`,
    and the midpoint norm bound satisfies `M0 * M1 <= ((M0 + M1)/2)^2`. -/
theorem riesz_thorin_interpolation_bounds {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t u0 u1 M0 M1 : K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0l : 0 ≤ u0) (hu0u : u0 ≤ 1) (hu1l : 0 ≤ u1) (hu1u : u1 ≤ 1) :
    let ut := (1 - t) * u0 + t * u1
    0 ≤ ut ∧ ut ≤ 1 ∧
    M0 * M1 ≤ ((M0 + M1) / 2) ^ 2 ∧
    ((1 - (1 / 2 : K)) * 0 + (1 / 2 : K) * (1 / 2 : K) = 1 / 4) := by
  intro ut
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨by positivity, ?_, by nlinarith [sq_nonneg (M0 - M1)], by norm_num⟩
  simp only [ut]
  nlinarith

/-- Bochner theorem `3x3` Toeplitz cosine kernel positivity:
    for any real `c = cos(theta)` with `-1 <= c <= 1`, the Toeplitz matrix
    `[[1, c, 2c^2-1], [c, 1, c], [2c^2-1, c, 1]]` has determinant `0` and all
    `2x2` principal minors nonnegative (`1 - c^2 >= 0` and `1 - (2c^2 - 1)^2 = 4 c^2 (1 - c^2) >= 0`). -/
theorem bochner_toeplitz_cosine_psd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let M : Matrix (Fin 3) (Fin 3) K := Matrix.of
      ![![1, c, 2 * c ^ 2 - 1], ![c, 1, c], ![2 * c ^ 2 - 1, c, 1]]
    M.det = 0 ∧
    0 ≤ 1 - c ^ 2 ∧
    1 - (2 * c ^ 2 - 1) ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) ∧
    0 ≤ 1 - (2 * c ^ 2 - 1) ^ 2 := by
  intro M
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  refine ⟨?_, h1c, by ring, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [M]
    ring
  · rw [show 1 - (2 * c ^ 2 - 1) ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) by ring]
    positivity

/-- Plancherel self-adjoint Parseval polarization identity over any commutative ring:
    `4 * <H x, H y> = ||H(x + y)||^2 - ||H(x - y)||^2 = 4 * n * <x, y>`. -/
theorem plancherel_polarization_hadamard2 {R : Type} [CommRing R] (x1 x2 y1 y2 : R) :
    (x1 + x2) * (y1 + y2) + (x1 - x2) * (y1 - y2) = 2 * (x1 * y1 + x2 * y2) := by
  ring
