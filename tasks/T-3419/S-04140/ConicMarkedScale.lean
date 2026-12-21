import Mathlib

namespace ConicMarkedScale

def beta (r j : ℚ) : ℚ := (r + j - 2) / (2 * r + j)
def gamma (r j : ℚ) : ℚ := (r + 2) / (2 * r + j)
def ordinaryBeta (s : ℚ) : ℚ := (s - 2) / (2 * s)

theorem beta_pos (r j : ℚ) (hr : 2 ≤ r) (hj : 1 ≤ j) :
    0 < beta r j := by
  unfold beta
  exact div_pos (by linarith) (by linarith)

theorem beta_add_gamma (r j : ℚ) (h : 2 * r + j ≠ 0) :
    beta r j + gamma r j = 1 := by
  unfold beta gamma
  rw [← add_div]
  convert div_self h using 1 <;> ring

theorem small_codegree_exponent (r j i : ℚ) (h : 2 * r + j ≠ 0) :
    (r + 2 - i) - gamma r j * (2 * r + j - i) = -(beta r j * i) := by
  have hg : gamma r j * (2 * r + j) = r + 2 := div_mul_cancel₀ _ h
  have hb : 1 - gamma r j = beta r j := by
    linarith [beta_add_gamma r j h]
  calc
    _ = (r + 2 - gamma r j * (2 * r + j)) - (1 - gamma r j) * i := by ring
    _ = _ := by rw [hg, sub_self, zero_sub, hb]

theorem gamma_bounds (r j : ℚ) (hr : 2 ≤ r) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    1 / 2 < gamma r j ∧ gamma r j ≤ 1 := by
  have h : 0 < 2 * r + j := by linarith
  unfold gamma
  constructor
  · apply (lt_div_iff₀ h).2
    linarith
  · apply (div_le_iff₀ h).2
    linarith

theorem gap_identity (r j : ℚ) (h : 2 * r + j ≠ 0) :
    2 * gamma r j - 1 = (4 - j) / (2 * r + j) := by
  unfold gamma
  field_simp [h] <;> ring

theorem large_codegree_gap (g : ℚ) (u : ℕ)
    (hg : 1 / 2 < g) (hg' : g ≤ 1) (hu : 1 ≤ u) :
    ((u / 2 : ℕ) : ℚ) - g * u ≤ -(2 * g - 1) := by
  by_cases h : u = 1
  · subst u
    norm_num
    linarith
  · have htwo : 2 ≤ u := by omega
    have htwoQ : 2 ≤ (u : ℚ) := by exact_mod_cast htwo
    have hf : 2 * (u / 2) ≤ u := by omega
    have hfQ : 2 * ((u / 2 : ℕ) : ℚ) ≤ (u : ℚ) := by exact_mod_cast hf
    have hmul := mul_le_mul_of_nonneg_right htwoQ (show 0 ≤ g - 1/2 by linarith)
    nlinarith only [hfQ, hmul]

theorem binary_marked_overlap_gap (r : ℚ) (u : ℕ) (hr : 2 ≤ r) (hu : 1 ≤ u) :
    ((u / 2 : ℕ) : ℚ) - gamma r 1 * u ≤ -(3 / (2 * r + 1)) := by
  have hg := gamma_bounds r 1 hr (by norm_num) (by norm_num)
  have h := large_codegree_gap (gamma r 1) u hg.1 hg.2 hu
  rwa [gap_identity r 1 (by linarith), show (4 : ℚ) - 1 = 3 by norm_num] at h

theorem two_marks_matches_unrestricted (r : ℚ) (hr : 0 < r) :
    beta r 2 = ordinaryBeta (2 * r + 2) := by
  have h : 2 * r + 2 ≠ 0 := by linarith
  have h' : (2 : ℚ) * (2 * r + 2) ≠ 0 := by positivity
  unfold beta ordinaryBeta
  field_simp [h, h'] <;> ring

theorem one_mark_matches_unrestricted (r : ℚ) (hr : 0 < r) :
    beta r 1 = ordinaryBeta ((4 * r + 2) / 3) := by
  have h : 2 * r + 1 ≠ 0 := by linarith
  have h' : (2 : ℚ) * ((4 * r + 2) / 3) ≠ 0 := by positivity
  unfold beta ordinaryBeta
  field_simp [h, h'] <;> ring

theorem binomial_second_correction (a : ℚ) :
    ((a * (2*a - 1))^2 - a * (2*a - 1) * (4*a - 1) / 3) / 2 =
    2 * a * (a-1) * (a-2) * (a-3) +
    (26/3) * a * (a-1) * (a-2) + (11/2) * a * (a-1) := by
  ring

end ConicMarkedScale
