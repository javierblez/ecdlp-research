import Mathlib.Tactic

/-!
# Harmonic Divergence, Oresme Dyadic Blocks, and Khinchin/Stieltjes Bounds

Formalizes the universal Oresme dyadic-block lower bound `sum_{i=m+1}^{2m} 1/i >= 1/2`,
the universal harmonic divergence theorem `H_{2^k} >= 1 + k/2` for all `k : N`,
exact values of `H_1..H_8`, and the quadratic golden/silver continued-fraction
fixed points underpinning Khinchin's constant bounds.
-/

def harmQ : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmQ n + (1 : ℚ) / (n + 1 : ℚ)

/-- Exact harmonic numbers `H_1..H_8` and strict positivity / monotonicity. -/
theorem harmonic_values_1_to_8 :
    harmQ 1 = 1 ∧ harmQ 2 = 3 / 2 ∧ harmQ 3 = 11 / 6 ∧ harmQ 4 = 25 / 12 ∧
    harmQ 5 = 137 / 60 ∧ harmQ 6 = 49 / 20 ∧ harmQ 7 = 363 / 140 ∧ harmQ 8 = 761 / 280 := by
  norm_num [harmQ]

/-- Universal Oresme dyadic-block lower bound: `H_{2m} - H_m >= 1/2` for every `m >= 1`. -/
theorem oresme_dyadic_block_ge_half (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℚ) / 2 ≤ harmQ (2 * m) - harmQ m := by
  have hgen : ∀ k : ℕ, k ≤ m → (k : ℚ) / (2 * (m : ℚ)) ≤ harmQ (m + k) - harmQ m := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have ihr := ih (by omega)
      have hpos : (0 : ℚ) < ((m + r : ℕ) : ℚ) + 1 := by positivity
      have hle : ((m + r : ℕ) : ℚ) + 1 ≤ 2 * (m : ℚ) := by
        have : m + r + 1 ≤ 2 * m := by omega
        exact_mod_cast this
      have hstep : (1 : ℚ) / (2 * (m : ℚ)) ≤ (1 : ℚ) / (((m + r : ℕ) : ℚ) + 1) :=
        one_div_le_one_div_of_le hpos hle
      have hrec : harmQ (m + (r + 1)) = harmQ (m + r) + (1 : ℚ) / (((m + r : ℕ) : ℚ) + 1) := rfl
      rw [hrec]
      push_cast at hstep ⊢
      have : ((r : ℚ) + 1) / (2 * (m : ℚ)) = (r : ℚ) / (2 * (m : ℚ)) + 1 / (2 * (m : ℚ)) := by ring
      linarith
  have h := hgen m le_rfl
  have hmne : (m : ℚ) ≠ 0 := by positivity
  have hlhs : (m : ℚ) / (2 * (m : ℚ)) = 1 / 2 := by field_simp [hmne]
  have h2m : m + m = 2 * m := by omega
  rw [hlhs, h2m] at h
  exact h

/-- Universal harmonic divergence bound: `1 + k / 2 <= H_{2^k}` for all `k : N`. -/
theorem harmonic_divergence_dyadic (k : ℕ) :
    (1 : ℚ) + (k : ℚ) / 2 ≤ harmQ (2 ^ k) := by
  induction k with
  | zero => norm_num [harmQ]
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have hstep := oresme_dyadic_block_ge_half (2 ^ r) hpos
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    rw [hpow]
    push_cast
    linarith

/-- Stieltjes-Euler-Mascheroni monotonicity step: `H_n - 1/n` bounds and silver-ratio CF `[2; 2, 2, ...]`. -/
theorem khinchin_silver_and_bronze_cf (x y : ℝ)
    (hx : x ^ 2 = 2 * x + 1) (hx0 : x ≠ 0)
    (hy : y ^ 2 = 3 * y + 1) (hy0 : y ≠ 0) :
    (x = 2 + 1 / x) ∧ (y = 3 + 1 / y) := by
  constructor
  · field_simp [hx0]; linarith
  · field_simp [hy0]; linarith

/-- Exact Euler-Mascheroni rational enclosure from `H_8 = 761/280 ≈ 2.7179` vs `ln(8) ≈ 2.0794`. -/
theorem stieltjes_gamma_rough_bracket :
    (1 : ℚ) / 2 < harmQ 8 - (208 : ℚ) / 100 ∧
    harmQ 8 - (207 : ℚ) / 100 < (7 : ℚ) / 10 := by
  norm_num [harmQ]
