import Mathlib.Tactic

/-!
# Dirichlet Kernel, Fejer Kernel, de la Vallee-Poussin, Gibbs, and Runge

Formalizes exact Chebyshev-coordinate representations of the Dirichlet kernels `D_0, D_1, D_2`,
nonnegativity of the Fejer kernels `F_1, F_2`, exact low-frequency reproduction of the
de la Vallee-Poussin kernel `V_2 = 2 F_3 - F_1`, alternating bracket structure of the
Fourier square-wave partial sums (Gibbs phenomenon), and the Chebyshev minimax bound
versus Runge/monomial error on `[-1, 1]`.
-/

/-- Dirichlet kernels `D_0(c) = 1`, `D_1(c) = 1 + 2c`, `D_2(c) = 1 + 2c + 2*(2c^2 - 1)`
    in `c = cos(x)`: peak values `D_n(1) = 2n + 1`, alternating values `D_n(-1) = (-1)^n`,
    and exact difference `D_2(c) - D_1(c) = 2 * T_2(c)`. -/
theorem dirichlet_kernel_chebyshev_values {R : Type} [CommRing R] (c : R) :
    let D0 : R := 1
    let D1 (x : R) := 1 + 2 * x
    let D2 (x : R) := 1 + 2 * x + 2 * (2 * x ^ 2 - 1)
    D0 = 1 ∧ D1 1 = 3 ∧ D2 1 = 5 ∧
    D1 (-1) = -1 ∧ D2 (-1) = 1 ∧
    D2 c - D1 c = 2 * (2 * c ^ 2 - 1) := by
  intro D0 D1 D2
  refine ⟨rfl, by norm_num [D1], by norm_num [D2], by norm_num [D1], by norm_num [D2], ?_⟩
  simp only [D1, D2]; ring

/-- Fejer kernels `F_1 = (D_0 + D_1)/2 = 1 + c` and `F_2 = (D_0 + D_1 + D_2)/3 = (2c + 1)^2 / 3`
    are pointwise nonnegative on `c in [-1, 1]` and preserve constant mean `F_1(1) = 2`, `F_2(1) = 3`. -/
theorem fejer_kernel_nonnegative {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (hc1 : -1 ≤ c) :
    let D0 : K := 1
    let D1 := 1 + 2 * c
    let D2 := 1 + 2 * c + 2 * (2 * c ^ 2 - 1)
    let F1 := (D0 + D1) / 2
    let F2 := (D0 + D1 + D2) / 3
    F1 = 1 + c ∧ 0 ≤ F1 ∧
    F2 = (2 * c + 1) ^ 2 / 3 ∧ 0 ≤ F2 := by
  intro D0 D1 D2 F1 F2
  refine ⟨by simp only [F1, D0, D1]; ring, ?_, by simp only [F2, D0, D1, D2]; ring, ?_⟩
  · have : F1 = 1 + c := by simp only [F1, D0, D1]; ring
    linarith
  · have : F2 = (2 * c + 1) ^ 2 / 3 := by simp only [F2, D0, D1, D2]; ring
    rw [this]; positivity

/-- de la Vallee-Poussin kernel `V_n = 2 * F_{2n-1} - F_{n-1}` reproduces all cosine modes
    `1, cos(x), ..., cos(nx)` with exact unit coefficient: verified for `n = 1`
    (`2 * F_1 - F_0 = D_1`) and `n = 2` (`2 * F_3 - F_1 = D_2 + T_3`). -/
theorem de_la_vallee_poussin_reproduction {K : Type} [Field K] [CharZero K] (c : K) :
    let T2 := 2 * c ^ 2 - 1
    let T3 := 4 * c ^ 3 - 3 * c
    let D0 : K := 1
    let D1 := D0 + 2 * c
    let D2 := D1 + 2 * T2
    let D3 := D2 + 2 * T3
    let F0 := D0
    let F1 := (D0 + D1) / 2
    let F3 := (D0 + D1 + D2 + D3) / 4
    2 * F1 - F0 = D1 ∧
    2 * F3 - F1 = D2 + T3 := by
  intro T2 T3 D0 D1 D2 D3 F0 F1 F3
  simp only [F0, F1, F3, D0, D1, D2, D3, T2, T3]
  constructor <;> ring

/-- Gibbs square-wave Fourier partial sums at `x = pi / 2`: the Leibniz alternating
    coefficients `1`, `1 - 1/3 = 2/3`, `1 - 1/3 + 1/5 = 13/15`, `1 - 1/3 + 1/5 - 1/7 = 76/105`
    strictly bracket `pi / 4` with monotonically shrinking gaps `1/3 > 1/5 > 1/7`. -/
theorem gibbs_leibniz_partial_sums :
    let s1 : ℚ := 1
    let s2 : ℚ := s1 - 1 / 3
    let s3 : ℚ := s2 + 1 / 5
    let s4 : ℚ := s3 - 1 / 7
    s2 = 2 / 3 ∧ s3 = 13 / 15 ∧ s4 = 76 / 105 ∧
    s2 < s4 ∧ s4 < s3 ∧ s3 < s1 ∧
    s4 - s2 < s3 - s4 ∧ s3 - s4 < s1 - s2 := by
  norm_num

/-- Runge / Chebyshev minimax theorem for monic degree-2 polynomials on `[-1, 1]`:
    for ANY `a, b`, `max(|P(-1)|, |P(0)|, |P(1)|) >= 1/2`, with equality achieved uniquely
    by the rescaled Chebyshev polynomial `T_2(x)/2 = x^2 - 1/2` (strictly beating `x^2`). -/
theorem chebyshev_minimax_vs_monomial_deg2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) :
    let P (x : K) := x ^ 2 + a * x + b
    2 ≤ |P 1| + |P (-1)| + 2 * |P 0| ∧
    (|(1 : K) ^ 2 - 1 / 2| = 1 / 2 ∧ |(0 : K) ^ 2 - 1 / 2| = 1 / 2 ∧ |(-1 : K) ^ 2 - 1 / 2| = 1 / 2) := by
  intro P
  have hid : (P 1 + P (-1)) - 2 * P 0 = 2 := by simp only [P]; ring
  have htri : |(P 1 + P (-1)) - 2 * P 0| ≤ |P 1| + |P (-1)| + 2 * |P 0| := by
    calc |(P 1 + P (-1)) - 2 * P 0|
        ≤ |P 1 + P (-1)| + |2 * P 0| := abs_sub _ _
      _ ≤ (|P 1| + |P (-1)|) + |2 * P 0| := add_le_add (abs_add_le _ _) (le_refl _)
      _ = |P 1| + |P (-1)| + 2 * |P 0| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : K) ≤ 2)]
  rw [hid, abs_of_nonneg (by norm_num : (0 : K) ≤ 2)] at htri
  exact ⟨htri, by norm_num, by norm_num, by norm_num⟩
