import Mathlib

namespace ECDLP.R977J0

/-- Positivity of the prime order r from the integer Hasse bound and p >= 121. -/
lemma pos_r_of_hasse (p t r : ℤ)
    (h_eq : r = p + 1 - t)
    (h_hasse : t * t <= 4 * p)
    (h_p : 121 <= p) : 0 < r := by
  by_contra hnot
  have hle : r <= 0 := le_of_not_gt hnot
  have htp : p + 1 <= t := by omega
  have hppos : 0 <= p + 1 := by omega
  have htpos : 0 <= t := by omega
  have hm : (p + 1) * (p + 1) <= t * t := mul_le_mul htp htp hppos htpos
  have htsq : (p + 1)^2 <= t^2 := by simpa [pow_two] using hm
  have hquad : 4 * p < (p + 1)^2 := by
    have hsqpos : 0 < (p - 1)^2 := sq_pos_of_ne_zero (by omega)
    nlinarith
  nlinarith [h_hasse, htsq, hquad]

/-- Bounded trace Diophantine reduction for embedding degree 3 on prime-order j=0 curves.

If `r = p + 1 - t`, `r` is prime, `t^2 <= 4p` (integer Hasse bound), `121 <= p`,
`r | p^2 + p + 1` and `r` does not divide `p - 1`, then `r | t^2 - t + 1` and
`t^2 - t + 1 = m*r` for an integer `m` with `1 <= m <= 5`.

Since `r > 0`, the quotient `(t^2 - t + 1)/r` is exactly this `m`, hence it also
lies in `{1,2,3,4,5}`.  The elimination of `m = 1` and `m = 3` (which force
`p` non-prime or `p ≡ 2 mod 3`) is treated in the accompanying Python report. -/
theorem embeddingDeg3_bounded_trace
    (p t r : ℤ)
    (h_eq : r = p + 1 - t)
    (h_rprime : Prime r)
    (h_hasse : t * t <= 4 * p)
    (h_p : 121 <= p)
    (h_dvd : r ∣ p * p + p + 1)
    (h_not : ¬ r ∣ p - 1) :
    r ∣ t * t - t + 1 ∧
    ∃ m : ℤ, m * r = t * t - t + 1 ∧ 1 ≤ m ∧ m ≤ 5 := by
  have hr_pos : 0 < r := pos_r_of_hasse p t r h_eq h_hasse h_p
  have hp_eq : p = r + t - 1 := by omega
  have hdiff : (p * p + p + 1) - (t * t - t + 1) = r * (r + 2 * t - 1) := by
    rw [hp_eq]
    ring
  have hsub : r ∣ (p * p + p + 1) - (t * t - t + 1) := by
    refine ⟨r + 2 * t - 1, ?_⟩
    exact hdiff
  have hdvd_t : r ∣ t * t - t + 1 := by
    have h := dvd_sub h_dvd hsub
    convert h using 1
    ring
  have hnum_pos : 0 < t * t - t + 1 := by
    nlinarith [sq_nonneg (2 * t - 1)]
  have h4t : 4 * t <= p + 4 := by
    by_contra hnot
    have hle : p + 5 <= 4 * t := by omega
    have hsq : (p + 5)^2 <= (4 * t)^2 := by
      have hfac : (4*t)^2 - (p+5)^2 = (4*t - (p+5)) * (4*t + (p+5)) := by ring
      have hnonneg : 0 <= (4*t - (p+5)) * (4*t + (p+5)) := by
        exact mul_nonneg (by omega) (by omega)
      nlinarith [hfac, hnonneg]
    have h16 : (4*t)^2 <= 64 * p := by nlinarith [h_hasse]
    have h2 : (p+5)^2 <= 64 * p := le_trans hsq h16
    have hpoly : p^2 - 54*p + 25 <= 0 := by nlinarith [h2]
    have hpos : 0 < p^2 - 54*p + 25 := by
      have hfac : p^2 - 54*p + 25 = (p - 121)*(p + 67) + 8132 := by ring
      have hprod : 0 <= (p - 121)*(p + 67) := by
        exact mul_nonneg (by omega) (by omega)
      rw [hfac]
      nlinarith
    nlinarith [hpoly, hpos]
  have hnum_le : t * t - t + 1 <= 5 * r := by
    have h2 : t * t - t + 1 <= 4 * p - t + 1 := by nlinarith [h_hasse]
    have h3 : 4 * p - t + 1 <= 5 * (p + 1 - t) := by nlinarith [h4t]
    calc
      t * t - t + 1 <= 4 * p - t + 1 := h2
      _ <= 5 * (p + 1 - t) := h3
      _ = 5 * r := by rw [h_eq]
  have hdvd_final : r ∣ t * t - t + 1 := hdvd_t
  obtain ⟨k, hk⟩ := hdvd_t
  have hk_eq : k * r = t * t - t + 1 := by rw [hk]; ring
  have hkpos : 0 < k := by
    have : 0 < r * k := by rw [← hk]; exact hnum_pos
    nlinarith
  have hk1 : 1 ≤ k := by omega
  have hk_le : k ≤ 5 := by
    by_contra hnot
    have hgt : 5 < k := by omega
    have hlt : 5 * r < k * r := mul_lt_mul_of_pos_right hgt hr_pos
    have hlt' : 5 * r < t * t - t + 1 := by simpa [hk_eq] using hlt
    nlinarith [hnum_le, hlt']
  refine ⟨?_, ?_⟩
  · exact hdvd_final
  · exact ⟨k, hk_eq, hk1, hk_le⟩

end ECDLP.R977J0
