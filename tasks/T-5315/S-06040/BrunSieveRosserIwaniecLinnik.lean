import Mathlib.Tactic

/-!
# Brun Sieve, Rosser-Iwaniec Alternating Bounds, Selberg Weights, and Linnik

Formalizes the Bonferroni/Brun alternating binomial sieve inequalities,
quadratic positivity of the Brun pure sieve truncation `1 - x + x^2 / 2`,
exact Cauchy-Schwarz optimality of Selberg sieve weights, and Linnik/Titchmarsh
exponent comparisons.
-/

/-- Brun / Bonferroni alternating binomial sum identity:
    `sum_{k=0}^{m} (-1)^k * C(n, k) = (-1)^m * C(n - 1, m)` for all `1 <= n` and `m : ℕ`,
    providing the exact upper (`m` even) and lower (`m` odd) Brun sieve inequalities. -/
theorem brun_sieve_alternating_binomial (n m : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) =
      (-1 : ℤ) ^ m * (Nat.choose (n - 1) m : ℤ) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => omega
    | succ d =>
      simp only [Nat.succ_sub_one]
      have hpascal : (Nat.choose (d + 1) (r + 1) : ℤ) =
          (Nat.choose d r : ℤ) + (Nat.choose d (r + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ d r
      rw [hpascal, pow_succ]
      ring

/-- Brun pure sieve parity corollary: even truncations overestimate `0` (`>= 0`) and
    odd truncations underestimate `0` (`<= 0`) for every `n >= 1`. -/
theorem brun_sieve_upper_lower_parity (n m : ℕ) (hn : 1 ≤ n) :
    (m % 2 = 0 → 0 ≤ ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) ∧
    (m % 2 = 1 → ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) ≤ 0) := by
  constructor
  · intro hev
    rw [brun_sieve_alternating_binomial n m hn, Even.neg_one_pow (Nat.even_iff.mpr hev)]
    positivity
  · intro hodd
    rw [brun_sieve_alternating_binomial n m hn, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
    simp only [neg_mul, one_mul, Left.neg_nonpos_iff]
    exact Nat.cast_nonneg _

/-- Rosser-Iwaniec / Brun quadratic upper-bound majorant:
    `1 - x + x^2 / 2 >= 1/2 > 0` for all `x`, and exact cubic correction
    `1 - x + x^2 / 2 - x^3 / 6` at `x = 1` equals `1/3 < 1/2`. -/
theorem brun_quadratic_majorant_positive {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    (1 / 2 : K) ≤ 1 - x + x ^ 2 / 2 ∧
    (0 : K) < 1 - x + x ^ 2 / 2 ∧
    ((1 : ℚ) - 1 + 1 / 2 - 1 / 6 = 1 / 3) := by
  have hid : (1 - x + x ^ 2 / 2) - 1 / 2 = (x - 1) ^ 2 / 2 := by ring
  have hnn : 0 ≤ (x - 1) ^ 2 / 2 := by positivity
  refine ⟨by linarith, by linarith, by norm_num⟩

/-- Selberg sieve optimal 2-term weights via Cauchy-Schwarz:
    minimizing `w1^2 / g1 + w2^2 / g2` subject to `w1 + w2 = 1` (`g1, g2 > 0`)
    achieves the exact global minimum `1 / (g1 + g2)` at `w_i = g_i / (g1 + g2)`. -/
theorem selberg_sieve_two_term_minimum {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g1 g2 w1 w2 : K) (hg1 : 0 < g1) (hg2 : 0 < g2) (hw : w1 + w2 = 1) :
    1 / (g1 + g2) ≤ w1 ^ 2 / g1 + w2 ^ 2 / g2 ∧
    ((g1 / (g1 + g2)) ^ 2 / g1 + (g2 / (g1 + g2)) ^ 2 / g2 = 1 / (g1 + g2)) := by
  have hg10 : g1 ≠ 0 := ne_of_gt hg1
  have hg20 : g2 ≠ 0 := ne_of_gt hg2
  have hs : 0 < g1 + g2 := by linarith
  have hs0 : g1 + g2 ≠ 0 := ne_of_gt hs
  have hw2 : w2 = 1 - w1 := by linarith
  constructor
  · have hid : (w1 ^ 2 / g1 + w2 ^ 2 / g2) - 1 / (g1 + g2) =
        ((g1 + g2) * w1 - g1) ^ 2 / (g1 * g2 * (g1 + g2)) := by
      rw [hw2]; field_simp [hg10, hg20, hs0]; ring
    have hnn : 0 ≤ ((g1 + g2) * w1 - g1) ^ 2 / (g1 * g2 * (g1 + g2)) := by positivity
    linarith
  · field_simp [hg10, hg20, hs0]

/-- Historical Linnik constant improvement chain (`p(a, q) <= C * q^L`):
    Heath-Brown (`11/2`), Xylouris 2011 (`5`), and strict improvement over
    Pan (`5448`) -> Jutila (`80`) -> Heath-Brown (`11/2`) -> Xylouris (`5`). -/
theorem linnik_constant_improvement_chain :
    (5 : ℚ) < 518 / 100 ∧ (518 / 100 : ℚ) < 11 / 2 ∧
    (11 / 2 : ℚ) < 17 / 2 ∧ (17 / 2 : ℚ) < 80 ∧ (80 : ℚ) < 5448 := by
  norm_num
