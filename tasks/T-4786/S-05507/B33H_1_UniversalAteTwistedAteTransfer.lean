import Mathlib.Tactic.Ring

namespace B33H_1

private lemma dvd_pow_sub_pow (r a b : ℤ) (hab : r ∣ a - b) : ∀ m : ℕ, r ∣ a ^ m - b ^ m := by
  intro m
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    rcases ih with ⟨q1, hq1⟩
    rcases hab with ⟨q2, hq2⟩
    refine ⟨a * q1 + b ^ n * q2, ?_⟩
    calc a ^ (n + 1) - b ^ (n + 1)
        = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by rw [pow_succ, pow_succ]; ring
      _ = a * (r * q1) + b ^ n * (r * q2) := by rw [hq1, hq2]
      _ = r * (a * q1 + b ^ n * q2) := by ring

/-- Universal Ate & Sextic Twisted-Ate Pairing Loop Exponent Transfer Theorem over `ℤ`. -/
theorem universal_ate_and_twisted_ate_transfer (r p T : ℤ) (k e d : ℕ)
    (hpk : r ∣ p ^ k - 1) (hTe : r ∣ T - p ^ e) :
    (∀ m : ℕ, r ∣ T ^ m - p ^ (e * m)) ∧
    (r ∣ T ^ k - 1) ∧
    (r ∣ p ^ (2 * d) - p ^ d + 1 →
      r ∣ p ^ (3 * d) + 1 ∧ r ∣ p ^ (6 * d) - 1 ∧
      (r ∣ T - p ^ d → r ∣ T ^ 2 - T + 1)) := by
  have hpow : ∀ m : ℕ, r ∣ T ^ m - p ^ (e * m) := fun m => by
    rw [pow_mul]
    exact dvd_pow_sub_pow r T (p ^ e) hTe m
  have hTk : r ∣ T ^ k - 1 := by
    have h1 := hpow k
    have h2 : r ∣ (p ^ k) ^ e - 1 ^ e := dvd_pow_sub_pow r (p ^ k) 1 hpk e
    rw [← pow_mul, mul_comm k e, one_pow] at h2
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    calc T ^ k - 1 = (T ^ k - p ^ (e * k)) + (p ^ (e * k) - 1) := by ring
      _ = r * q1 + r * q2 := by rw [hq1, hq2]
      _ = r * (q1 + q2) := by ring
  refine ⟨hpow, hTk, ?_⟩
  intro hphi
  have h2d : p ^ (2 * d) = (p ^ d) ^ 2 := by rw [mul_comm 2 d, pow_mul]
  have h3d : p ^ (3 * d) = (p ^ d) ^ 3 := by rw [mul_comm 3 d, pow_mul]
  have h6d : p ^ (6 * d) = (p ^ d) ^ 6 := by rw [mul_comm 6 d, pow_mul]
  rcases hphi with ⟨q, hq⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(p ^ d + 1) * q, ?_⟩
    rw [h3d]; rw [h2d] at hq
    calc (p ^ d) ^ 3 + 1 = (p ^ d + 1) * ((p ^ d) ^ 2 - p ^ d + 1) := by ring
      _ = (p ^ d + 1) * (r * q) := by rw [hq]
      _ = r * ((p ^ d + 1) * q) := by ring
  · refine ⟨((p ^ d) ^ 3 - 1) * (p ^ d + 1) * q, ?_⟩
    rw [h6d]; rw [h2d] at hq
    calc (p ^ d) ^ 6 - 1 = ((p ^ d) ^ 3 - 1) * (p ^ d + 1) * ((p ^ d) ^ 2 - p ^ d + 1) := by ring
      _ = ((p ^ d) ^ 3 - 1) * (p ^ d + 1) * (r * q) := by rw [hq]
      _ = r * (((p ^ d) ^ 3 - 1) * (p ^ d + 1) * q) := by ring
  · intro hTd
    rcases hTd with ⟨qt, hqt⟩
    refine ⟨(T + p ^ d - 1) * qt + q, ?_⟩
    rw [h2d] at hq
    calc T ^ 2 - T + 1
        = (T + p ^ d - 1) * (T - p ^ d) + ((p ^ d) ^ 2 - p ^ d + 1) := by ring
      _ = (T + p ^ d - 1) * (r * qt) + r * q := by rw [hqt, hq]
      _ = r * ((T + p ^ d - 1) * qt + q) := by ring

end B33H_1
