import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B45H_1

def t0BW6 (u : ℤ) : ℤ := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3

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

/-- Universal `BW6` (El Housni-Guillevic 2020, `k = 6, j = 0`, covering `BW6-761, BW6-753, ...`)
    Exact Cyclotomic Factorization & Minimal Embedding Degree `k = 6` Theorem over `ℤ`. -/
theorem universal_bw6_exact_minimal_embedding_6
    (u r p : ℤ)
    (hr3 : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (hpt : r ∣ (p - (t0BW6 u - 1))) :
    ((t0BW6 u - 1) ^ 2 - (t0BW6 u - 1) + 1 = 3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * r) ∧
    (r ∣ (p ^ 2 - p + 1)) ∧
    (r ∣ (p ^ 3 + 1)) ∧
    (r ∣ (p ^ 6 - 1)) ∧
    (¬(r ∣ 2) → ¬(r ∣ 3) → ∀ d : ℕ, d ∣ 6 → d < 6 → ¬(r ∣ (p ^ d - 1))) := by
  have hcyc : (t0BW6 u - 1) ^ 2 - (t0BW6 u - 1) + 1 = 3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * r := by
    unfold t0BW6
    calc (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3 - 1) ^ 2 -
          (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3 - 1) + 1
        = ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * ((u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) := by ring
      _ = ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * (3 * r) := by rw [← hr3]
      _ = 3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * r := by ring
  have hp6poly : r ∣ (p ^ 2 - p + 1) := by
    rcases hpt with ⟨q, hq⟩
    have hp_eq : p = (t0BW6 u - 1) + r * q := by linarith
    refine ⟨3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) + (2 * (t0BW6 u - 1) - 1) * q + r * q ^ 2, ?_⟩
    rw [hp_eq]
    calc ((t0BW6 u - 1) + r * q) ^ 2 - ((t0BW6 u - 1) + r * q) + 1
        = ((t0BW6 u - 1) ^ 2 - (t0BW6 u - 1) + 1) + r * ((2 * (t0BW6 u - 1) - 1) * q + r * q ^ 2) := by ring
      _ = 3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) * r + r * ((2 * (t0BW6 u - 1) - 1) * q + r * q ^ 2) := by rw [hcyc]
      _ = r * (3 * ((u - 1) ^ 4 + (u - 1) ^ 2 + 1) + (2 * (t0BW6 u - 1) - 1) * q + r * q ^ 2) := by ring
  have hp3p : r ∣ (p ^ 3 + 1) := by
    have : p ^ 3 + 1 = (p + 1) * (p ^ 2 - p + 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hp6poly _
  have hp6 : r ∣ (p ^ 6 - 1) := by
    have : p ^ 6 - 1 = (p ^ 3 - 1) * (p ^ 3 + 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hp3p _
  refine ⟨hcyc, hp6poly, hp3p, hp6, ?_⟩
  intro hnd2 hnd3 d hd6 hlt hpd
  have h2or3 : d ∣ 2 ∨ d ∣ 3 := by
    interval_cases d <;> first | exact absurd hd6 (by decide) | (left; decide) | (right; decide)
  rcases h2or3 with hd2 | hd3
  · have h2 : r ∣ (p ^ 2 - 1) := dvd_trans hpd (pow_sub_one_dvd hd2)
    have h3 : r ∣ 3 := by
      have : (3 : ℤ) = (p + 2) * (p ^ 2 - p + 1) - (p + 1) * (p ^ 2 - 1) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hp6poly _) (dvd_mul_of_dvd_right h2 _)
    exact hnd3 h3
  · have h3 : r ∣ (p ^ 3 - 1) := dvd_trans hpd (pow_sub_one_dvd hd3)
    have h2 : r ∣ 2 := by
      have : (2 : ℤ) = (p ^ 3 + 1) - (p ^ 3 - 1) := by ring
      rw [this]; exact dvd_sub hp3p h3
    exact hnd2 h2

end B45H_1
