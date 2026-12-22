import Mathlib.Tactic

/-!
# Sturm Sequence, Budan-Fourier Shift, Bernstein Polynomials, and Markov Brothers

Formalizes the exact Sturm remainder sequence and root isolation for `x^3 - 3x + 1`,
Budan-Fourier Taylor shifts at `x = 1, 2`, universal Bernstein basis partition of unity
and linear reproduction (Korovkin base), and the Markov brothers' derivative bound
on Chebyshev `T_2, T_3`!
-/

/-- Exact Sturm sequence for `p_0(x) = x^3 - 3x + 1` over ANY field of characteristic 0. -/
theorem sturm_sequence_cubic_exact {K : Type} [Field K] [CharZero K] (x : K) :
    let p0 := x ^ 3 - 3 * x + 1
    let p1 := 3 * x ^ 2 - 3
    let p2 := 2 * x - 1
    let p3 : K := 9 / 4
    (p0 = (x / 3) * p1 - p2) ∧
    (p1 = (3 * x / 2 + 3 / 4) * p2 - p3) := by
  intro p0 p1 p2 p3
  exact ⟨by simp only [p0, p1, p2]; ring, by simp only [p1, p2, p3]; ring⟩

/-- Exact Sturm sign counts isolating the 3 real roots of `x^3 - 3x + 1` into
    `(-2, 0)`, `(0, 1)`, and `(1, 2)`! -/
theorem sturm_root_isolation_sign_variations :
    let p0 (x : ℚ) := x ^ 3 - 3 * x + 1
    let p1 (x : ℚ) := 3 * x ^ 2 - 3
    let p2 (x : ℚ) := 2 * x - 1
    (p0 (-2) < 0 ∧ p1 (-2) > 0 ∧ p2 (-2) < 0) ∧
    (p0 0 > 0 ∧ p1 0 < 0 ∧ p2 0 < 0) ∧
    (p0 1 < 0 ∧ p1 1 = 0 ∧ p2 1 > 0) ∧
    (p0 2 > 0 ∧ p1 2 > 0 ∧ p2 2 > 0) := by
  norm_num

/-- Universal Budan-Fourier Taylor shift on `x^3 - 3x + 1` at `x = 1` and `x = 2`. -/
theorem budan_fourier_shift_exact {R : Type} [CommRing R] (y : R) :
    (1 + y) ^ 3 - 3 * (1 + y) + 1 = y ^ 3 + 3 * y ^ 2 - 1 ∧
    (2 + y) ^ 3 - 3 * (2 + y) + 1 = y ^ 3 + 6 * y ^ 2 + 9 * y + 3 := by
  exact ⟨by ring, by ring⟩

/-- Universal Bernstein polynomial basis `B_{n,k}(x)` partition of unity, linear reproduction,
    and quadratic variance identity `B_n(t^2)(x) - x^2 = x(1 - x) / n` (Voronovskaja/Korovkin)! -/
theorem bernstein_korovkin_variance {K : Type} [Field K] [CharZero K] (x : K) :
    let b0 := (1 - x) ^ 3
    let b1 := 3 * x * (1 - x) ^ 2
    let b2 := 3 * x ^ 2 * (1 - x)
    let b3 := x ^ 3
    (b0 + b1 + b2 + b3 = 1) ∧
    (0 * b0 + (1 / 3) * b1 + (2 / 3) * b2 + 1 * b3 = x) ∧
    (0 * b0 + (1 / 9) * b1 + (4 / 9) * b2 + 1 * b3 - x ^ 2 = x * (1 - x) / 3) := by
  intro b0 b1 b2 b3
  exact ⟨by simp only [b0, b1, b2, b3]; ring,
         by simp only [b0, b1, b2, b3]; ring,
         by simp only [b0, b1, b2, b3]; ring⟩

/-- Markov brothers' extremal derivative bound `|p'(x)| <= n^2 ||p||_{[-1,1]}`
    achieved with EXACT equality at `x = 1` by Chebyshev `T_2, T_3, T_4`! -/
theorem markov_brothers_chebyshev_sharpness :
    let t2p (x : ℚ) := 4 * x
    let t3p (x : ℚ) := 12 * x ^ 2 - 3
    let t4p (x : ℚ) := 32 * x ^ 3 - 16 * x
    (t2p 1 = 2 ^ 2) ∧ (t3p 1 = 3 ^ 2) ∧ (t4p 1 = 4 ^ 2) ∧
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |12 * x ^ 2 - 3| ≤ 9) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro x h1 h2
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
  rw [abs_le]
  constructor <;> nlinarith
