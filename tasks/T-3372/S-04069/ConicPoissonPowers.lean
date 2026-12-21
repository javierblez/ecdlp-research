import Mathlib

namespace ConicPoissonPowers

/-- Loss from the shared vertices in the critical sampling regime. -/
def samplingLoss (r : ℚ) : ℚ := (r - 2) / (2 * r)

/-- Exponent for two distinct involutions with fully occupied alternating cycles. -/
def distinctExponent (r j c : ℚ) : ℚ :=
  -1 + c - (r - 2) * j / (2 * r)

/-- Exponent for two witnesses sharing chords of the same involution. -/
def sameExponent (r t : ℚ) : ℚ :=
  -2 + 2 * t / r

def poissonGap (r : ℚ) : ℚ :=
  min (samplingLoss r) (2 / r)

theorem distinct_exponent_at_least_four
    (r j c : ℚ) (hr : 4 ≤ r) (hc : 0 ≤ c) (hcycle : 4 * c ≤ j) :
    distinctExponent r j c ≤ -1 := by
  have hden : 0 < 2 * r := by linarith
  have hprod : c * (2 * r) ≤ (r - 2) * j := by
    calc
      _ ≤ (r - 2) * (4 * c) := by
        have h := mul_nonneg (show 0 ≤ r - 4 by linarith) hc
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcycle (by linarith)
  have hquot : c ≤ (r - 2) * j / (2 * r) := (le_div_iff₀ hden).2 hprod
  unfold distinctExponent
  linarith

theorem distinct_exponent_three
    (j c : ℚ) (hc : c ≤ 1) (hcycle : 4 * c ≤ j) :
    distinctExponent 3 j c ≤ -(2 / 3) := by
  norm_num [distinctExponent]
  linarith

theorem same_exponent_bound (r t : ℚ) (hr : 0 < r) (ht : t ≤ r - 1) :
    sameExponent r t ≤ -(2 / r) := by
  have hquot : 2 * t / r ≤ 2 - 2 / r := by
    apply (div_le_iff₀ hr).2
    rw [sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith
  unfold sameExponent
  linarith

/-- The overlap counts are integers. The cyclic part of each alternating
component forces four vertices, and the total matching has 2r vertices. -/
theorem distinct_exponent_bound
    (r j c : ℕ) (hr : 3 ≤ r) (hcycle : 4 * c ≤ j) (hcap : 2 * c ≤ r) :
    distinctExponent (r : ℚ) (j : ℚ) (c : ℚ) ≤ -(2 / (r : ℚ)) := by
  have hcycleQ : 4 * (c : ℚ) ≤ (j : ℚ) := by exact_mod_cast hcycle
  by_cases h : r = 3
  · subst r
    have hc : c ≤ 1 := by omega
    have hcQ : (c : ℚ) ≤ 1 := by exact_mod_cast hc
    exact distinct_exponent_three (j : ℚ) (c : ℚ) hcQ hcycleQ
  · have hr4 : 4 ≤ r := by omega
    have hrQ : 4 ≤ (r : ℚ) := by exact_mod_cast hr4
    have hc : 0 ≤ (c : ℚ) := by positivity
    have hmain := distinct_exponent_at_least_four (r : ℚ) (j : ℚ) (c : ℚ) hrQ hc hcycleQ
    have hpos : 0 < (r : ℚ) := by linarith
    have htwo : 2 / (r : ℚ) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
    linarith

theorem poissonGap_pos (r : ℚ) (hr : 3 ≤ r) : 0 < poissonGap r := by
  have hpos : 0 < r := by linarith
  have hLoss : 0 < samplingLoss r := by
    unfold samplingLoss
    exact div_pos (by linarith) (by linarith)
  have hTwo : 0 < 2 / r := div_pos (by norm_num) hpos
  exact lt_min hLoss hTwo

theorem poissonGap_le_samplingLoss (r : ℚ) : poissonGap r ≤ samplingLoss r :=
  min_le_left _ _

theorem poissonGap_le_two_div (r : ℚ) : poissonGap r ≤ 2 / r :=
  min_le_right _ _

/-- For an acyclic overlap, the loss from the shared vertices alone suffices. -/
theorem acyclic_overlap_gap (r j : ℚ) (hr : 3 ≤ r) (hj : 1 ≤ j) :
    -(samplingLoss r * j) ≤ -poissonGap r := by
  have hnonneg : 0 ≤ samplingLoss r := by
    unfold samplingLoss
    exact div_nonneg (by linarith) (by linarith)
  have hmul : samplingLoss r ≤ samplingLoss r * j := by
    simpa using mul_le_mul_of_nonneg_left hj hnonneg
  have hgap := poissonGap_le_samplingLoss r
  linarith

theorem samplingLoss_le_two_div_iff (r : ℚ) (hr : 0 < r) :
    samplingLoss r ≤ 2 / r ↔ r ≤ 6 := by
  have hden : 0 < 2 * r := by linarith
  have hmul : (2 / r) * (2 * r) = 4 := by
    calc
      _ = ((2 / r) * r) * 2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hr.ne']; norm_num
  unfold samplingLoss
  rw [div_le_iff₀ hden, hmul]
  constructor <;> intro h <;> linarith

theorem poissonGap_eq_sampling_of_le_six (r : ℚ) (hr : 0 < r) (h : r ≤ 6) :
    poissonGap r = samplingLoss r :=
  min_eq_left ((samplingLoss_le_two_div_iff r hr).2 h)

theorem poissonGap_eq_two_div_of_six_le (r : ℚ) (h : 6 ≤ r) :
    poissonGap r = 2 / r := by
  have hr : 0 < r := by linarith
  by_cases heq : r = 6
  · subst r
    norm_num [poissonGap, samplingLoss]
  · apply min_eq_right
    have hn : ¬ samplingLoss r ≤ 2 / r := by
      intro hs
      have h6 := (samplingLoss_le_two_div_iff r hr).1 hs
      exact heq (by linarith)
    exact (lt_of_not_ge hn).le

/-- One positive gap for the sampling error and both kinds of overlaps. -/
theorem critical_overlap_gaps
    (r j c t : ℕ) (hr : 3 ≤ r) (hcycle : 4 * c ≤ j) (hcap : 2 * c ≤ r)
    (ht : t + 1 ≤ r) :
    0 < poissonGap (r : ℚ) ∧
      -samplingLoss (r : ℚ) ≤ -poissonGap (r : ℚ) ∧
      distinctExponent (r : ℚ) (j : ℚ) (c : ℚ) ≤ -poissonGap (r : ℚ) ∧
      sameExponent (r : ℚ) (t : ℚ) ≤ -poissonGap (r : ℚ) := by
  have hrQ : 3 ≤ (r : ℚ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℚ) := by linarith
  have htQ : (t : ℚ) + 1 ≤ (r : ℚ) := by exact_mod_cast ht
  have hSampling := poissonGap_le_samplingLoss (r : ℚ)
  have hOverlap := poissonGap_le_two_div (r : ℚ)
  have hDistinct := distinct_exponent_bound r j c hr hcycle hcap
  have hSame := same_exponent_bound (r : ℚ) (t : ℚ) hpos (by linarith)
  exact ⟨poissonGap_pos (r : ℚ) hrQ, by linarith, by linarith, by linarith⟩

end ConicPoissonPowers
