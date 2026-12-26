import Mathlib

namespace ECDLP.R977J0

/-- Bounded trace Diophantine reduction for embedding degree 3 on
prime-order j=0 curves. Hypotheses: r = p + 1 - t, r prime,
t*t <= 4*p (integer Hasse bound), 121 <= p, r | p^2+p+1, r not | p-1.
Conclusion: r | t^2-t+1 and 1 <= (t^2-t+1)/r <= 5. -/
theorem embeddingDeg3_bounded_trace
    (p t r : ℤ)
    (h_eq : r = p + 1 - t)
    (_h_rprime : Prime r)
    (h_hasse : t * t <= 4 * p)
    (h_p : 121 <= p)
    (h_dvd : r ∣ p * p + p + 1)
    (_h_not : ¬ r ∣ p - 1) :
    r ∣ t * t - t + 1 ∧
    1 ≤ (t * t - t + 1) / r ∧
    (t * t - t + 1) / r ≤ 5 := by
  have hr_pos : 0 < r := by
    by_contra hnot
    have htp : p + 1 ≤ t := by omega
    nlinarith [h_hasse, h_p,
      mul_nonneg (show (0 : ℤ) ≤ t - (p + 1) by omega)
        (show (0 : ℤ) ≤ t + (p + 1) by omega),
      sq_pos_of_ne_zero (show (p - 1) ≠ 0 by omega)]
  have hp_eq : p = r + t - 1 := by omega
  have hdiff : (p * p + p + 1) - (t * t - t + 1) = r * (r + 2 * t - 1) := by
    rw [hp_eq]; ring
  have hdvd_t : r ∣ t * t - t + 1 := by
    have hsub : r ∣ (p * p + p + 1) - (t * t - t + 1) := ⟨r + 2 * t - 1, hdiff⟩
    have h := dvd_sub h_dvd hsub
    convert h using 1
    ring
  have hnum_pos : 0 < t * t - t + 1 := by
    nlinarith [sq_nonneg (2 * t - 1)]
  have h4t : 4 * t ≤ p + 4 := by
    by_contra hnot
    have hle : p + 5 ≤ 4 * t := by omega
    nlinarith [h_hasse, h_p,
      mul_nonneg (show (0 : ℤ) ≤ 4 * t - (p + 5) by omega)
        (show (0 : ℤ) ≤ 4 * t + (p + 5) by omega),
      mul_nonneg (show (0 : ℤ) ≤ p - 121 by omega)
        (show (0 : ℤ) ≤ p + 67 by omega)]
  have hnum_le : t * t - t + 1 ≤ 5 * r := by
    nlinarith [h_hasse, h4t, h_eq]
  obtain ⟨k, hk⟩ := hdvd_t
  have hdvd_final : r ∣ t * t - t + 1 := ⟨k, hk⟩
  have hquot : (t * t - t + 1) / r = k := by
    rw [hk]
    exact Int.mul_ediv_cancel_left k (ne_of_gt hr_pos)
  have hkpos : 0 < k := by
    have h : 0 < r * k := by rw [← hk]; exact hnum_pos
    nlinarith
  have hk_le : k ≤ 5 := by
    by_contra hnot
    have hgt : 5 < k := by omega
    have hlt : 5 * r < k * r := mul_lt_mul_of_pos_right hgt hr_pos
    nlinarith [hnum_le, hk, hlt]
  exact ⟨hdvd_final, by rw [hquot]; omega, by rw [hquot]; exact hk_le⟩

end ECDLP.R977J0
