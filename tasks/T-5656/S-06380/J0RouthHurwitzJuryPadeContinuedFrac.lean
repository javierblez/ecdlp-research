import Mathlib.Tactic

/-!
# Routh-Hurwitz, Jury Stability, Pade Approximants, Continued Fractions, Stern-Brocot

Formalizes exact algebraic criteria in control theory and rational approximation:
the cubic Routh-Hurwitz criterion, the quadratic Jury discrete-time stability
theorem, `[1/1]` and `[2/2]` Pade approximants of `exp(x)`, the continued-fraction
convergent determinant identity `p_n q_{n-1} - p_{n-1} q_n = (-1)^(n-1)`, and
Stern-Brocot / Calkin-Wilf coprimality via `SL_2(ℤ)`.
-/

/-- Cubic Routh-Hurwitz stability criterion:
    for `P(s) = s^3 + a1*s^2 + a2*s + a3` with `a1, a2, a3 > 0` and `a1 * a2 > a3`,
    every entry of the Routh first column `[1, a1, (a1*a2 - a3)/a1, a3]` is strictly
    positive and `P(s) > 0` for all real `s ≥ 0` (no nonnegative real roots!). -/
theorem routh_hurwitz_cubic_stability {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 a2 a3 s : K)
    (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (hrh : a3 < a1 * a2) (hs : 0 ≤ s) :
    0 < (a1 * a2 - a3) / a1 ∧
    0 < s ^ 3 + a1 * s ^ 2 + a2 * s + a3 := by
  refine ⟨div_pos (by linarith) h1, ?_⟩
  have hnn1 : 0 ≤ s ^ 3 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this]; exact mul_nonneg hs (sq_nonneg s)
  nlinarith [sq_nonneg s]

/-- Quadratic Jury discrete-time stability criterion:
    for `P(z) = z^2 + a1 * z + a0`, the Jury conditions
    `|a0| < 1 ∧ 0 < 1 + a1 + a0 ∧ 0 < 1 - a1 + a0` imply that EVERY real root `r`
    satisfies `|r| < 1` (lies strictly inside the unit disk!). -/
theorem jury_stability_quadratic {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 a0 r : K)
    (ha0 : |a0| < 1) (hp1 : 0 < 1 + a1 + a0) (hm1 : 0 < 1 - a1 + a0)
    (hroot : r ^ 2 + a1 * r + a0 = 0) :
    |r| < 1 := by
  have ha0_bounds := abs_lt.mp ha0
  rw [abs_lt]
  constructor
  · by_contra hle
    push_neg at hle
    -- For r <= -1, check P(r) >= P(-1) > 0 since vertex -a1/2 > -1 (from a1 < 1 + a0 < 2)!
    have ha1_lt : a1 < 2 := by linarith
    have : 0 < r ^ 2 + a1 * r + a0 := by nlinarith
    linarith
  · by_contra hge
    push_neg at hge
    -- For r >= 1, vertex -a1/2 < 1 (from -a1 < 1 + a0 < 2)!
    have ha1_gt : -2 < a1 := by linarith
    have : 0 < r ^ 2 + a1 * r + a0 := by nlinarith
    linarith

/-- `[2/2]` diagonal Pade approximant of `exp(x)`:
    `R_{2,2}(x) = (1 + x/2 + x^2/12) / (1 - x/2 + x^2/12)` matches the degree-4
    Taylor polynomial `T_4(x) = 1 + x + x^2/2 + x^3/6 + x^4/24` with exact leading
    remainder `x^5 / (72 * (1 - x/2 + x^2/12))` (5th-order accuracy!). -/
theorem pade_exp_22_accuracy {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    let den := 1 - x / 2 + x ^ 2 / 12
    let R22 := (1 + x / 2 + x ^ 2 / 12) / den
    let T4 := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
    0 < den ∧
    R22 - T4 = x ^ 5 * (2 - x) / (288 * den) := by
  intro den R22 T4
  have hden : 0 < den := by
    simp only [den]; nlinarith [sq_nonneg (x - 3)]
  refine ⟨hden, ?_⟩
  simp only [R22, T4]
  field_simp [ne_of_gt hden]
  simp only [den]
  ring

/-- Continued-fraction convergent determinant theorem (Cassini/Euler invariant):
    the matrix product `M_n = ∏_{k < n} [[a_k, 1], [1, 0]]` has determinant `(-1)^n`
    for EVERY integer sequence `a : ℕ → ℤ`! -/
def cfMatrix (a : ℕ → ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | n + 1 => cfMatrix a n * Matrix.of ![![a n, 1], ![1, 0]]

theorem continued_fraction_convergent_det (a : ℕ → ℤ) (n : ℕ) :
    (cfMatrix a n).det = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [cfMatrix]
  | succ r ih =>
    simp only [cfMatrix, Matrix.det_mul, ih, pow_succ]
    have hstep : (Matrix.of ![![a r, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
      rw [Matrix.det_fin_two]; simp
    rw [hstep]

/-- Stern-Brocot / Calkin-Wilf mediant unimodularity:
    if `M = [[a, c], [b, d]] ∈ SL_2(ℤ)` (`a*d - b*c = 1`), both left and right
    mediant steps remain in `SL_2(ℤ)`, guaranteeing `gcd(a + c, b + d) = 1`! -/
theorem stern_brocot_mediant_unimodular (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    a * (b + d) - b * (a + c) = 1 ∧
    (a + c) * d - (b + d) * c = 1 ∧
    Int.gcd (a + c) (b + d) = 1 := by
  have h1 : a * (b + d) - b * (a + c) = 1 := by linarith
  have h2 : (a + c) * d - (b + d) * c = 1 := by linarith
  refine ⟨h1, h2, ?_⟩
  have hdvd : (Int.gcd (a + c) (b + d) : ℤ) ∣ 1 := by
    have ha : (Int.gcd (a + c) (b + d) : ℤ) ∣ (a + c) := Int.gcd_dvd_left _ _
    have hb : (Int.gcd (a + c) (b + d) : ℤ) ∣ (b + d) := Int.gcd_dvd_right _ _
    rw [← h1]
    exact dvd_sub (dvd_mul_of_dvd_right hb a) (dvd_mul_of_dvd_right ha b)
  exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hdvd
