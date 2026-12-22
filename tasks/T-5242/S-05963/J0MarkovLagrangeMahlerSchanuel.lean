import Mathlib.Tactic

/-!
# Markov-Lagrange Spectrum, Hurwitz Constant, Mahler Measure, and Lehmer/Smyth

Formalizes the Markov Diophantine equation and Vieta involution, monotonicity of the
Markov-Lagrange numbers strictly below the accumulation point `3`, Hurwitz golden/silver
ratios, Lehmer's degree-10 palindromic polynomial root bracket, and Smyth's minimal
non-reciprocal plastic-number polynomial bracket.
-/

/-- Markov equation `x^2 + y^2 + z^2 = 3 * x * y * z`: the Vieta involution
    `(x, y, z) -> (x, y, 3 * x * y - z)` preserves solutions identically, and
    the first seven positive Markov triples satisfy the equation. -/
theorem markov_vieta_involution_and_triples :
    (∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
      x ^ 2 + y ^ 2 + (3 * x * y - z) ^ 2 = 3 * x * y * (3 * x * y - z)) ∧
    let ok (x y z : ℤ) := x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z
    ok 1 1 1 ∧ ok 1 1 2 ∧ ok 1 2 5 ∧ ok 1 5 13 ∧ ok 2 5 29 ∧ ok 1 13 34 ∧ ok 5 13 194 := by
  refine ⟨fun x y z h => ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  linear_combination h

/-- Markov-Lagrange squared values `L(z)^2 = 9 - 4 / z^2`: strictly increasing for
    `z >= 1`, strictly below the accumulation point `3^2 = 9`, and equal to
    `5`, `8`, `221/25`, `1517/169` at `z = 1, 2, 5, 13`. -/
theorem markov_lagrange_below_three {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z1 z2 : K) (h1 : 0 < z1) (h12 : z1 < z2) :
    let Lsq (z : K) := 9 - 4 / z ^ 2
    Lsq z1 < Lsq z2 ∧ Lsq z2 < 9 ∧
    Lsq 1 = 5 ∧ Lsq 2 = 8 ∧ Lsq 5 = 221 / 25 ∧ Lsq 13 = 1517 / 169 := by
  intro Lsq
  have hsq1 : 0 < z1 ^ 2 := by positivity
  have hsq2 : 0 < z2 ^ 2 := by nlinarith
  have hlt : z1 ^ 2 < z2 ^ 2 := by nlinarith
  refine ⟨?_, ?_, by norm_num [Lsq], by norm_num [Lsq], by norm_num [Lsq], by norm_num [Lsq]⟩
  · simp only [Lsq]
    have : 4 / z2 ^ 2 < 4 / z1 ^ 2 := by
      exact div_lt_div_of_pos_left (by norm_num) hsq1 hlt
    linarith
  · simp only [Lsq]
    have : 0 < 4 / z2 ^ 2 := by positivity
    linarith

/-- Hurwitz irrationality constants from the first two Markov triples:
    the golden ratio equation `phi^2 - phi - 1 = 0` has discriminant `5` (`L_1 = sqrt(5)`),
    and the silver ratio equation `s^2 - 2*s - 1 = 0` has discriminant `8` (`L_2 = sqrt(8)`). -/
theorem hurwitz_golden_and_silver_discriminants {K : Type} [Field K] [CharZero K]
    (phi s : K) (hphi : phi ^ 2 = phi + 1) (hs : s ^ 2 = 2 * s + 1) :
    (2 * phi - 1) ^ 2 = 5 ∧
    (s - 1) ^ 2 = 2 ∧
    (2 * s - 2) ^ 2 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 4 * hphi
  · linear_combination hs
  · linear_combination 4 * hs

/-- Lehmer's degree-10 Mahler-measure polynomial
    `L(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1` is palindromic
    (`x^10 * L(x^{-1}) = L(x)`), satisfies `L(1) = -1` and `L(-1) = 1`, and brackets
    Lehmer's root strictly inside `(1176/1000, 1177/1000)`. -/
theorem mahler_measure_lehmer_polynomial {K : Type} [Field K] (x : K) (hx : x ≠ 0) :
    let L (t : K) := t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1
    x ^ 10 * L x⁻¹ = L x ∧
    L 1 = -1 ∧
    L (-1) = 1 ∧
    ((1176 / 1000 : ℚ) ^ 10 + (1176 / 1000) ^ 9 - (1176 / 1000) ^ 7 - (1176 / 1000) ^ 6 -
      (1176 / 1000) ^ 5 - (1176 / 1000) ^ 4 - (1176 / 1000) ^ 3 + (1176 / 1000) + 1 < 0) ∧
    (0 < (1177 / 1000 : ℚ) ^ 10 + (1177 / 1000) ^ 9 - (1177 / 1000) ^ 7 - (1177 / 1000) ^ 6 -
      (1177 / 1000) ^ 5 - (1177 / 1000) ^ 4 - (1177 / 1000) ^ 3 + (1177 / 1000) + 1) := by
  intro L
  refine ⟨?_, by simp only [L]; ring, by simp only [L]; ring, by norm_num, by norm_num⟩
  simp only [L]
  field_simp [hx]
  ring

/-- Smyth's minimal non-reciprocal Mahler-measure polynomial (plastic number)
    `P(x) = x^3 - x - 1` has discriminant `-23`, is non-reciprocal
    (`P(1) = -1` while `P(-1) = -1`, `x^3 * P(x^{-1}) = 1 - x^2 - x^3`), and brackets
    the plastic number strictly inside `(1324/1000, 1325/1000)`. -/
theorem mahler_measure_smyth_plastic_number {K : Type} [Field K] (x : K) (hx : x ≠ 0) :
    let P (t : K) := t ^ 3 - t - 1
    x ^ 3 * P x⁻¹ = 1 - x ^ 2 - x ^ 3 ∧
    (-4 * (-1 : ℤ) ^ 3 - 27 * (-1 : ℤ) ^ 2 = -23) ∧
    ((1324 / 1000 : ℚ) ^ 3 - (1324 / 1000) - 1 < 0) ∧
    (0 < (1325 / 1000 : ℚ) ^ 3 - (1325 / 1000) - 1) := by
  intro P
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  simp only [P]
  field_simp [hx]
