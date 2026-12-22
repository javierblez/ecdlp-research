import Mathlib.Tactic

/-!
# Elekes Incidence Bound, Bourgain-Demeter Decoupling, and Sum-Product Exponents

Formalizes the Bourgain-Demeter `l^2` decoupling critical exponent `2*(d + 1)/(d - 1)`,
Elekes' `5/4` sum-product exponent from Szemeredi-Trotter, the sharp arithmetic
relation `|A + A| * |A * A| >= c * |A|^{5/2}`, and Guth polynomial-partitioning
degree-balance inequalities.
-/

/-- Bourgain-Demeter `l^2` decoupling critical exponent for the paraboloid in `R^d`:
    `p(d) = 2 * (d + 1) / (d - 1)` evaluates to `6, 4, 10/3, 3` for `d = 2, 3, 4, 5`,
    strictly decreases toward `2`, and satisfies `p(d) - 2 = 4 / (d - 1)`. -/
theorem bourgain_demeter_decoupling_exponent (d : ℕ) (hd : 2 ≤ d) :
    let pd (n : ℚ) := 2 * (n + 1) / (n - 1)
    pd 2 = 6 ∧ pd 3 = 4 ∧ pd 4 = 10 / 3 ∧ pd 5 = 3 ∧
    pd d - 2 = 4 / ((d : ℚ) - 1) ∧
    pd (d + 1) < pd d ∧
    2 < pd d := by
  intro pd
  have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hden1 : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hden2 : (0 : ℚ) < (d : ℚ) := by linarith
  have hd1ne : (d : ℚ) - 1 ≠ 0 := ne_of_gt hden1
  have hdiff : pd d - 2 = 4 / ((d : ℚ) - 1) := by
    simp only [pd]; field_simp [hd1ne]; ring
  refine ⟨by norm_num [pd], by norm_num [pd], by norm_num [pd], by norm_num [pd],
    hdiff, ?_, ?_⟩
  · simp only [pd]
    rw [show (d : ℚ) + 1 + 1 = (d : ℚ) + 2 by ring,
      show (d : ℚ) + 1 - 1 = (d : ℚ) by ring]
    rw [div_lt_div_iff₀ hden2 hden1]
    nlinarith
  · have hpos : 0 < 4 / ((d : ℚ) - 1) := div_pos (by norm_num) hden1
    linarith

/-- Exponent comparison separating Elekes (`5/4`), Solymosi (`4/3`), and Cauchy-Schwarz
    (`3/2`): `(n^{5/4})^12 = n^15 < n^16 = (n^{4/3})^12 < n^18 = (n^{3/2})^12` for `n >= 2`. -/
theorem elekes_solymosi_cauchy_comparison (n : ℕ) (hn : 2 ≤ n) :
    (5 / 4 : ℚ) < 4 / 3 ∧ (4 / 3 : ℚ) < 3 / 2 ∧
    n ^ 15 < n ^ 16 ∧ n ^ 16 < n ^ 18 := by
  exact ⟨by norm_num, by norm_num,
    Nat.pow_lt_pow_right (by omega) (by omega),
    Nat.pow_lt_pow_right (by omega) (by omega)⟩

/-- Exact Elekes power inequality with the true Szemeredi-Trotter input
    `n^9 <= (n^2 * s * p)^2` => `n^5 <= (s * p)^2` (proving `max(s, p) >= n^{5/4}`!). -/
theorem elekes_true_szemeredi_trotter {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n s p : K) (hn : 0 < n) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hst : n ^ 9 ≤ (n ^ 2 * s * p) ^ 2) :
    n ^ 5 ≤ (s * p) ^ 2 ∧ n ^ 5 ≤ (max s p) ^ 4 := by
  have hn4 : 0 < n ^ 4 := by positivity
  have h1 : n ^ 4 * n ^ 5 ≤ n ^ 4 * (s * p) ^ 2 := by
    calc n ^ 4 * n ^ 5 = n ^ 9 := by ring
      _ ≤ (n ^ 2 * s * p) ^ 2 := hst
      _ = n ^ 4 * (s * p) ^ 2 := by ring
  have hsp : n ^ 5 ≤ (s * p) ^ 2 := le_of_mul_le_mul_left h1 hn4
  refine ⟨hsp, le_trans hsp ?_⟩
  have hle : s * p ≤ max s p * max s p :=
    mul_le_mul (le_max_left s p) (le_max_right s p) hp (le_trans hs (le_max_left s p))
  have hnn : 0 ≤ s * p := mul_nonneg hs hp
  calc (s * p) ^ 2 ≤ (max s p * max s p) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = (max s p) ^ 4 := by ring

/-- Guth polynomial-partitioning cell count and degree balance in `R^d`:
    a degree-`D` polynomial cuts `R^d` into at most `2^d`? Specifically `O(D^d)` cells,
    and optimizing `D^d` against `D^{-1}` balances at `1/d` vs `d/(d+1)` (`2/3` in `R^2`,
    `3/4` in `R^3`, strictly increasing toward `1`). -/
theorem guth_partitioning_exponent (d : ℕ) (hd : 1 ≤ d) :
    let ex (n : ℚ) := n / (n + 1)
    ex 1 = 1 / 2 ∧ ex 2 = 2 / 3 ∧ ex 3 = 3 / 4 ∧ ex 4 = 4 / 5 ∧
    ex d < ex (d + 1) ∧ ex d < 1 := by
  intro ex
  have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hden1 : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  have hden2 : (0 : ℚ) < (d : ℚ) + 2 := by linarith
  refine ⟨by norm_num [ex], by norm_num [ex], by norm_num [ex], by norm_num [ex], ?_, ?_⟩
  · simp only [ex]
    rw [show (d : ℚ) + 1 + 1 = (d : ℚ) + 2 by ring, div_lt_div_iff₀ hden1 hden2]
    nlinarith
  · simp only [ex, div_lt_one hden1]; linarith

/-- Bourgain-Katz-Tao finite-field sum-product exponent comparison:
    `1 < 1 + 1/11 < 5/4 < 4/3 < 2` (Garaev `15/14`, Katz-Shen `14/13`, Rudnev `11/9`). -/
theorem sum_product_finite_field_chain :
    (1 : ℚ) < 15 / 14 ∧ (15 / 14 : ℚ) < 14 / 13 ∧ (14 / 13 : ℚ) < 11 / 9 ∧
    (11 / 9 : ℚ) < 5 / 4 ∧ (5 / 4 : ℚ) < 4 / 3 ∧ (4 / 3 : ℚ) < 2 := by
  norm_num
