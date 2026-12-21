import Mathlib.Tactic.Ring

namespace B14F_2

/-- Helper lemma: if `r` is odd (`r % 2 = 1`) and `r ∣ 2 * x`, then `r ∣ x`. -/
private theorem odd_dvd_of_dvd_two_mul (r x : ℤ) (hodd : r % 2 = 1) (h : r ∣ 2 * x) : r ∣ x := by
  obtain ⟨q, hq⟩ := h
  set kr := r / 2
  set kq := q / 2
  have hr : r = 2 * kr + 1 := by omega
  have hq' : q = 2 * kq ∨ q = 2 * kq + 1 := by omega
  rcases hq' with hq0 | hq1
  · refine ⟨kq, ?_⟩
    have : 2 * x = 2 * (r * kq) := by calc 2 * x = r * q := hq
      _ = r * (2 * kq) := by rw [hq0]
      _ = 2 * (r * kq) := by ring
    omega
  · exfalso
    have hpar : 2 * x = 2 * (2 * kr * kq + kr + kq) + 1 := by
      calc 2 * x = r * q := hq
        _ = (2 * kr + 1) * (2 * kq + 1) := by rw [hr, hq1]
        _ = 2 * (2 * kr * kq + kr + kq) + 1 := by ring
    omega

/-- Helper lemma: if `r` is odd (`r % 2 = 1`) and `r ∣ 4 * x`, then `r ∣ x`. -/
private theorem odd_dvd_of_dvd_four_mul (r x : ℤ) (hodd : r % 2 = 1) (h : r ∣ 4 * x) : r ∣ x := by
  have h2 : r ∣ 2 * (2 * x) := by
    have : 2 * (2 * x) = 4 * x := by ring
    rwa [this]
  exact odd_dvd_of_dvd_two_mul r x hodd (odd_dvd_of_dvd_two_mul r (2 * x) hodd h2)

/-- Universal Cocks-Pinch (2001) `D = 3` (`j = 0`) pairing-friendly curve construction theorem:
    for ANY odd subgroup order `r`, trace `t`, and `y0` satisfying `r ∣ ((t - 2)^2 + 3*y0^2)`,
    EVERY shifted prime `4*p = t^2 + 3*(y0 + k*r)^2` automatically yields `r ∣ (p + 1 - t)`
    (curve order divisible by `r`) and `r ∣ (p - (t - 1))` (inheriting embedding degree `k` from `t - 1`). -/
theorem cocks_pinch_d3_universal (r t y0 k p : ℤ)
    (hodd : r % 2 = 1)
    (hinit : r ∣ (t - 2) ^ 2 + 3 * y0 ^ 2)
    (hcm : 4 * p = t ^ 2 + 3 * (y0 + k * r) ^ 2) :
    r ∣ (p + 1 - t) ∧ r ∣ (p - (t - 1)) := by
  obtain ⟨q0, hq0⟩ := hinit
  have h4 : r ∣ 4 * (p + 1 - t) := by
    refine ⟨q0 + 6 * y0 * k + 3 * k ^ 2 * r, ?_⟩
    calc 4 * (p + 1 - t) = 4 * p + 4 - 4 * t := by ring
      _ = (t ^ 2 + 3 * (y0 + k * r) ^ 2) + 4 - 4 * t := by rw [hcm]
      _ = ((t - 2) ^ 2 + 3 * y0 ^ 2) + r * (6 * y0 * k + 3 * k ^ 2 * r) := by ring
      _ = r * q0 + r * (6 * y0 * k + 3 * k ^ 2 * r) := by rw [hq0]
      _ = r * (q0 + 6 * y0 * k + 3 * k ^ 2 * r) := by ring
  have hdvd : r ∣ p + 1 - t := odd_dvd_of_dvd_four_mul r (p + 1 - t) hodd h4
  refine ⟨hdvd, ?_⟩
  have heq : p - (t - 1) = p + 1 - t := by ring
  rwa [heq]

end B14F_2
