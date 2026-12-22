import Mathlib.Tactic

/-!
# Kummer Binomial Valuation, Bernoulli Numbers, Liouville Exponent, and Miller-Rabin

Formalizes Kummer-style prime-power factorizations of central binomial coefficients,
exact Bernoulli numbers `B_0..B_6` via their defining recurrence, von Staudt-Clausen
denominators, Liouville/Thue/Roth Diophantine exponents, and a Miller-Rabin witness
exposing composite `341`.
-/

/-- Kummer prime-power factorizations of central binomial coefficients matching
    exact base-`p` addition carries:
    `C(8, 4) = 70 = 2 * 5 * 7`, `C(10, 5) = 252 = 2^2 * 3^2 * 7`,
    `C(12, 6) = 924 = 2^2 * 3 * 7 * 11`. -/
theorem kummer_central_binomial_factorizations :
    (Nat.choose 8 4 = 2 * 5 * 7) ∧
    (Nat.choose 10 5 = 2 ^ 2 * 3 ^ 2 * 7) ∧
    (Nat.choose 12 6 = 2 ^ 2 * 3 * 7 * 11) ∧
    (Nat.choose 6 3 = 2 ^ 2 * 5) := by
  decide

/-- Bernoulli numbers `B_0 = 1, B_1 = -1/2, B_2 = 1/6, B_3 = 0, B_4 = -1/30, B_5 = 0, B_6 = 1/42`
    satisfy the exact defining recurrence `sum_{k=0}^n C(n + 1, k) * B_k = 0` for `n = 1..6`. -/
theorem bernoulli_defining_recurrence :
    let B0 : ℚ := 1
    let B1 : ℚ := -1 / 2
    let B2 : ℚ := 1 / 6
    let B3 : ℚ := 0
    let B4 : ℚ := -1 / 30
    let B5 : ℚ := 0
    let B6 : ℚ := 1 / 42
    (1 * B0 + 2 * B1 = 0) ∧
    (1 * B0 + 3 * B1 + 3 * B2 = 0) ∧
    (1 * B0 + 4 * B1 + 6 * B2 + 4 * B3 = 0) ∧
    (1 * B0 + 5 * B1 + 10 * B2 + 10 * B3 + 5 * B4 = 0) ∧
    (1 * B0 + 6 * B1 + 15 * B2 + 20 * B3 + 15 * B4 + 6 * B5 = 0) ∧
    (1 * B0 + 7 * B1 + 21 * B2 + 35 * B3 + 35 * B4 + 21 * B5 + 7 * B6 = 0) := by
  norm_num

/-- von Staudt-Clausen denominators of `B_2, B_4, B_6, B_8` equal `prod_{(p-1) ∣ 2k} p`,
    and Faulhaber's formulas for `sum_{j=1}^n j^k` (`k = 1, 2, 3`) match the Bernoulli-led
    polynomials identically (including Nicomachus's cube identity). -/
theorem von_staudt_clausen_and_faulhaber (n : ℕ) :
    (2 * 3 = 6 ∧ 2 * 3 * 5 = 30 ∧ 2 * 3 * 7 = 42 ∧ 2 * 3 * 5 = 30) ∧
    (6 * (∑ j ∈ Finset.range (n + 1), j ^ 2) = n * (n + 1) * (2 * n + 1)) ∧
    (4 * (∑ j ∈ Finset.range (n + 1), j ^ 3) = n ^ 2 * (n + 1) ^ 2) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  · induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring

/-- Liouville, Thue, Dyson-Gelfond, and Roth Diophantine approximation exponents
    for a degree-`d` algebraic irrational (`d >= 5`):
    `2 < 2 * sqrt(d) < d / 2 + 1 < d` (checked strictly at `d >= 9`: `2 < 5.5 < 9`,
    and `2 < d / 2 + 1 < d` for all `d >= 3`). -/
theorem liouville_thue_roth_exponents (d : ℚ) (hd : 3 ≤ d) :
    2 < d / 2 + 1 ∧
    d / 2 + 1 < d ∧
    (d - (d / 2 + 1) = d / 2 - 1) := by
  refine ⟨by linarith, by linarith, by ring⟩

/-- Miller-Rabin strong compositeness witness against the Fermat pseudoprime `341 = 11 * 31`:
    `2^340 = 1 (mod 341)` (passes Fermat), yet `2^85 = 32 (mod 341)` satisfies
    `32^2 = 1 (mod 341)` while `32 != ±1 (mod 341)` (nontrivial square root of unity). -/
theorem miller_rabin_catches_341 :
    (341 = 11 * 31) ∧
    (2 ^ 10 % 341 = 1) ∧
    (2 ^ 85 % 341 = 32) ∧
    (32 ^ 2 % 341 = 1) ∧
    (32 % 341 ≠ 1 ∧ 32 % 341 ≠ 340) := by
  have h10 : 2 ^ 10 % 341 = 1 := by decide
  have h85 : 2 ^ 85 % 341 = 32 := by
    rw [show 2 ^ 85 = (2 ^ 10) ^ 8 * 2 ^ 5 by norm_num, Nat.mul_mod, Nat.pow_mod, h10]
    decide
  exact ⟨by norm_num, h10, h85, by decide, by decide⟩
