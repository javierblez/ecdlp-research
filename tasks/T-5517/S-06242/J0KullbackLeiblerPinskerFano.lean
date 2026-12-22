import Mathlib.Tactic

/-!
# Kullback-Leibler / Chi-Squared Pinsker, Data Processing, Bregman, and Jeffreys

Formalizes the sharp binary `chi^2` Pinsker inequality `chi^2(p || q) >= 4 * (p - q)^2`,
exact total-variation contraction under a binary symmetric channel (data processing),
the 3-point Bregman Pythagorean identity, and symmetrized Jeffreys divergence positivity.
-/

/-- Sharp binary `chi^2` Pinsker inequality:
    for `p, q` with `0 < q < 1`, the Pearson `chi^2` divergence
    `(p - q)^2 / q + (p - q)^2 / (1 - q)` equals `(p - q)^2 / (q * (1 - q))` and
    is always `>= 4 * (p - q)^2` (since `q * (1 - q) <= 1 / 4`!). -/
theorem pinsker_binary_chi_squared {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q : K) (hq0 : 0 < q) (hq1 : q < 1) :
    let chi2 := (p - q) ^ 2 / q + (p - q) ^ 2 / (1 - q)
    chi2 = (p - q) ^ 2 / (q * (1 - q)) ∧
    4 * (p - q) ^ 2 ≤ chi2 := by
  intro chi2
  have h1q : 0 < 1 - q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1qne : 1 - q ≠ 0 := ne_of_gt h1q
  have hprod : 0 < q * (1 - q) := mul_pos hq0 h1q
  have heq : chi2 = (p - q) ^ 2 / (q * (1 - q)) := by
    simp only [chi2]; field_simp [hqne, h1qne]; ring
  refine ⟨heq, ?_⟩
  rw [heq, le_div_iff₀ hprod]
  have hqmax : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  nlinarith [sq_nonneg (p - q)]

/-- Data-processing inequality on a binary symmetric channel `BSC(e)` (`0 <= e <= 1/2`):
    passing `(p, 1 - p)` and `(q, 1 - q)` through `BSC(e)` maps `p -> (1 - e)*p + e*(1 - p)`,
    shrinking the gap by EXACT factor `1 - 2 * e in [0, 1]`. -/
theorem data_processing_bsc_contraction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q e : K) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) :
    let T (u : K) := (1 - e) * u + e * (1 - u)
    T p - T q = (1 - 2 * e) * (p - q) ∧
    |T p - T q| ≤ |p - q| := by
  intro T
  have heq : T p - T q = (1 - 2 * e) * (p - q) := by simp only [T]; ring
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * e)]
  have hle : 1 - 2 * e ≤ 1 := by linarith
  nlinarith [abs_nonneg (p - q)]

/-- Bregman divergence 3-point Pythagorean identity for the squared Euclidean norm
    `D(x, y) = (x1 - y1)^2 + (x2 - y2)^2`:
    `D(x, y) + D(y, z) - D(x, z) = -2 * ((x1 - y1) * (y1 - z1) + (x2 - y2) * (y2 - z2))`. -/
theorem bregman_three_point_identity {R : Type} [CommRing R]
    (x1 x2 y1 y2 z1 z2 : R) :
    let D (u1 u2 v1 v2 : R) := (u1 - v1) ^ 2 + (u2 - v2) ^ 2
    D x1 x2 y1 y2 + D y1 y2 z1 z2 - D x1 x2 z1 z2 =
      -2 * ((x1 - y1) * (y1 - z1) + (x2 - y2) * (y2 - z2)) := by
  intro D
  simp only [D]
  ring

/-- Symmetrized Jeffreys / reverse-KL rational core nonnegativity:
    for `p, q > 0`, `(p - q) * (1 / q - 1 / p) = (p - q)^2 / (p * q) >= 0`,
    vanishing iff `p = q`! -/
theorem jeffreys_divergence_nonneg {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q : K) (hp : 0 < p) (hq : 0 < q) :
    (p - q) * (1 / q - 1 / p) = (p - q) ^ 2 / (p * q) ∧
    0 ≤ (p - q) * (1 / q - 1 / p) ∧
    ((p - q) * (1 / q - 1 / p) = 0 ↔ p = q) := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hpq : 0 < p * q := mul_pos hp hq
  have heq : (p - q) * (1 / q - 1 / p) = (p - q) ^ 2 / (p * q) := by
    field_simp [hp0, hq0]
  rw [heq]
  refine ⟨rfl, div_nonneg (sq_nonneg _) (le_of_lt hpq), ?_⟩
  constructor
  · intro h
    have hsq : (p - q) ^ 2 = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpq)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h; subst h; simp
