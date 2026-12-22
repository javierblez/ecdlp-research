import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B43H_1

def rBN (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
def pBN (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

private theorem sub_dvd_pow_sub_pow_z (a b : ℤ) (n : ℕ) : (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ]; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_left (a - b) (b ^ n))

private theorem pow_sub_one_dvd {x : ℤ} {d n : ℕ} (hd : d ∣ n) : (x ^ d - 1) ∣ (x ^ n - 1) := by
  rcases hd with ⟨q, rfl⟩
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow_z (x ^ d) 1 q

/-- UNCONDITIONAL Universal Barreto-Naehrig (`BN`, `k = 12, j = 0`) Exact Minimal Embedding Degree
    Theorem over `ℤ`: for EVERY `u ≠ 0` (ZERO primality or coprimality hypotheses!), `r_BN ∣ (p_BN^12 - 1)`
    and `¬(r_BN ∣ (p_BN^d - 1))` for EVERY proper divisor `d ∣ 12` (`d < 12`)! -/
theorem universal_bn_unconditional_minimal_embedding_12 (u : ℤ) :
    (rBN u % 2 = 1) ∧
    (u ≠ 0 → 1 < rBN u ∧ ¬(rBN u ∣ 2)) ∧
    (rBN u ∣ ((pBN u) ^ 12 - 1)) ∧
    (u ≠ 0 → ∀ d : ℕ, d ∣ 12 → d < 12 → ¬(rBN u ∣ ((pBN u) ^ d - 1))) := by
  have hodd : rBN u % 2 = 1 := by
    unfold rBN
    have : 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1 =
        2 * (18 * u ^ 4 + 18 * u ^ 3 + 9 * u ^ 2 + 3 * u) + 1 := by ring
    omega
  have hgt1 : u ≠ 0 → 1 < rBN u := by
    intro hu
    unfold rBN
    have hsq : 4 * (36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) =
        (12 * u ^ 2 + 6 * u + 1) ^ 2 + 3 * (2 * u + 1) ^ 2 := by ring
    by_cases hneg1 : u = -1
    · subst hneg1; norm_num
    · have h2u : (2 * u + 1) ^ 2 ≥ 9 := by
        have hcases : u ≤ -2 ∨ u ≥ 1 := by omega
        rcases hcases with h | h <;> nlinarith
      nlinarith [sq_nonneg (12 * u ^ 2 + 6 * u + 1)]
  have hnd2 : u ≠ 0 → ¬(rBN u ∣ 2) := by
    intro hu ⟨q, hq⟩
    have hgt : 1 < rBN u := hgt1 hu
    have hge3 : 3 ≤ rBN u := by omega
    have hq_ge : q ≤ 0 ∨ q ≥ 1 := by omega
    rcases hq_ge with hle | hge
    · nlinarith
    · nlinarith
  have hpr : pBN u - 6 * u ^ 2 = rBN u := by unfold pBN rBN; ring
  have h6p : (6 * u ^ 2) ^ 6 + 1 =
      (1296 * u ^ 8 - 1296 * u ^ 7 + 648 * u ^ 6 - 216 * u ^ 5 +
       72 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) * rBN u := by
    unfold rBN; ring
  have hbez4 : (1 - 4 * u + 12 * u ^ 2 - 24 * u ^ 3 + 36 * u ^ 4 - 72 * u ^ 5 +
      216 * u ^ 6 - 432 * u ^ 7) * rBN u +
      (2 * u + 6 * u ^ 2 + 12 * u ^ 3) * ((6 * u ^ 2) ^ 4 - 1) = 1 := by
    unfold rBN; ring
  have hbez6 : (1296 * u ^ 8 - 1296 * u ^ 7 + 648 * u ^ 6 - 216 * u ^ 5 +
      72 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) * rBN u -
      ((6 * u ^ 2) ^ 6 - 1) = 2 := by
    unfold rBN; ring
  have hfull_x : rBN u ∣ ((6 * u ^ 2) ^ 12 - 1) := by
    have hfac : (6 * u ^ 2) ^ 12 - 1 = ((6 * u ^ 2) ^ 6 - 1) * ((6 * u ^ 2) ^ 6 + 1) := by ring
    rw [hfac, h6p]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hfull_p : rBN u ∣ ((pBN u) ^ 12 - 1) := by
    have hdiff : rBN u ∣ ((pBN u) ^ 12 - (6 * u ^ 2) ^ 12) := by
      rw [← hpr]; exact sub_dvd_pow_sub_pow_z (pBN u) (6 * u ^ 2) 12
    have hsplit : (pBN u) ^ 12 - 1 = ((pBN u) ^ 12 - (6 * u ^ 2) ^ 12) + ((6 * u ^ 2) ^ 12 - 1) := by ring
    rw [hsplit]; exact dvd_add hdiff hfull_x
  refine ⟨hodd, fun hu => ⟨hgt1 hu, hnd2 hu⟩, hfull_p, ?_⟩
  intro hu d hd12 hlt hp_dvd
  have hdiff : rBN u ∣ ((pBN u) ^ d - (6 * u ^ 2) ^ d) := by
    rw [← hpr]; exact sub_dvd_pow_sub_pow_z (pBN u) (6 * u ^ 2) d
  have hx_dvd : rBN u ∣ ((6 * u ^ 2) ^ d - 1) := by
    have hsplit : (6 * u ^ 2) ^ d - 1 = ((pBN u) ^ d - 1) - ((pBN u) ^ d - (6 * u ^ 2) ^ d) := by ring
    rw [hsplit]; exact dvd_sub hp_dvd hdiff
  have h4or6 : d ∣ 4 ∨ d ∣ 6 := by
    interval_cases d <;> first | exact absurd hd12 (by decide) | (left; decide) | (right; decide)
  rcases h4or6 with hd4 | hd6
  · have h4 : rBN u ∣ ((6 * u ^ 2) ^ 4 - 1) := dvd_trans hx_dvd (pow_sub_one_dvd hd4)
    have h1 : rBN u ∣ 1 := by
      rw [← hbez4]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h4 _)
    have hgt : 1 < rBN u := hgt1 hu
    rcases h1 with ⟨q, hq⟩
    have hq_cases : q ≤ 0 ∨ q ≥ 1 := by omega
    rcases hq_cases with hle | hge <;> nlinarith
  · have h6 : rBN u ∣ ((6 * u ^ 2) ^ 6 - 1) := dvd_trans hx_dvd (pow_sub_one_dvd hd6)
    have h2 : rBN u ∣ 2 := by
      rw [← hbez6]
      exact dvd_sub (dvd_mul_left _ _) h6
    exact hnd2 hu h2

end B43H_1
