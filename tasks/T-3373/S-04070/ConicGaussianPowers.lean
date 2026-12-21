import Mathlib

namespace ConicGaussianPowers

def beta (r : ℚ) : ℚ := (r - 2) / (2 * r)

def meanExponent (r t : ℚ) : ℚ := 2 - 2 * t / r

def clusterFactor (s h : ℚ) : ℚ := 1 + h - s / 2

def clusterExponent (r t s h J : ℚ) : ℚ :=
  meanExponent r t * clusterFactor s h - beta r * J

theorem meanExponent_sub_beta_mul (r t : ℚ) (hr : r ≠ 0) :
    meanExponent r t - beta r * (2 * t) = 2 - t := by
  unfold meanExponent beta
  field_simp [hr] <;> ring

theorem one_sub_beta (r : ℚ) (hr : r ≠ 0) :
    1 - beta r = 1 / 2 + 1 / r := by
  unfold beta
  field_simp [hr] <;> ring

/-- Every connected cluster of at least three witnesses has a strictly
negative exponent after the Gaussian normalization. -/
theorem cluster_exponent_neg
    (r t s h J : ℚ) (ht : 3 ≤ t) (htr : t < r) (hs : 3 ≤ s)
    (hh : 0 ≤ h) (hJ : h ≤ J) (hcap : (2 * t) * clusterFactor s h ≤ J) :
    clusterExponent r t s h J < 0 := by
  have hr : 0 < r := by linarith
  have hbeta : 0 < beta r := by
    unfold beta
    exact div_pos (by linarith) (by linarith)
  have hu : 0 < meanExponent r t := by
    have hfrac : 2 * t / r < 2 := (div_lt_iff₀ hr).2 (by linarith)
    unfold meanExponent
    linarith
  let a := clusterFactor s h
  change meanExponent r t * a - beta r * J < 0
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hneg := mul_neg_of_pos_of_neg hu ha
    have hnonneg : 0 ≤ beta r * J := mul_nonneg hbeta.le (by linarith)
    linarith
  · have ha' : 1 + h - s / 2 = 0 := ha
    have hJpos : 0 < J := by linarith
    have hpos := mul_pos hbeta hJpos
    rw [ha, mul_zero]
    linarith
  · have hcap' : (2 * t) * a ≤ J := hcap
    have hmul := mul_le_mul_of_nonneg_left hcap' hbeta.le
    calc
      _ ≤ meanExponent r t * a - beta r * ((2 * t) * a) := by linarith
      _ = (meanExponent r t - beta r * (2 * t)) * a := by ring
      _ = (2 - t) * a := by rw [meanExponent_sub_beta_mul r t hr.ne']
      _ < 0 := mul_neg_of_neg_of_pos (by linarith) ha

theorem zero_cluster_factor_has_overlap
    (s h : ℕ) (hs : 3 ≤ s) (hzero : clusterFactor (s : ℚ) (h : ℚ) = 0) :
    1 ≤ h := by
  have hsQ : 3 ≤ (s : ℚ) := by exact_mod_cast hs
  by_contra hn
  have hz : h = 0 := by omega
  subst h
  norm_num [clusterFactor] at hzero
  linarith

/-- The cluster premise without truncated subtraction or division on natural counts. -/
theorem cluster_exponent_neg_nat
    (r t s h J : ℕ) (ht : 3 ≤ t) (htr : t < r) (hs : 3 ≤ s)
    (hJ : h ≤ J) (hcap : 2 * t * (1 + h) ≤ J + t * s) :
    clusterExponent (r : ℚ) (t : ℚ) (s : ℚ) (h : ℚ) (J : ℚ) < 0 := by
  have htQ : 3 ≤ (t : ℚ) := by exact_mod_cast ht
  have htrQ : (t : ℚ) < (r : ℚ) := by exact_mod_cast htr
  have hsQ : 3 ≤ (s : ℚ) := by exact_mod_cast hs
  have hJQ : (h : ℚ) ≤ (J : ℚ) := by exact_mod_cast hJ
  have hcapQ : 2 * (t : ℚ) * (1 + (h : ℚ)) ≤ (J : ℚ) + (t : ℚ) * (s : ℚ) := by
    exact_mod_cast hcap
  apply cluster_exponent_neg (r : ℚ) (t : ℚ) (s : ℚ) (h : ℚ) (J : ℚ)
    htQ htrQ hsQ (by positivity) hJQ
  unfold clusterFactor
  nlinarith only [hcapQ]

/-- Exponent in the upper bound for the codegree times the inclusion
weight of the other 2t-j labels. -/
def codegreeExponent (r t : ℚ) (j : ℕ) : ℚ :=
  max (t + 2 - (j : ℚ)) (t - (((j + 1) / 2 : ℕ) : ℚ)) -
    (1 - beta r) * (2 * t - (j : ℚ))

theorem ceilHalf_cast (j : ℕ) :
    (((j + 1) / 2 : ℕ) : ℚ) = (j : ℚ) / 2 + ((j % 2 : ℕ) : ℚ) / 2 := by
  have h : 2 * ((j + 1) / 2) = j + j % 2 := by omega
  have hQ : 2 * (((j + 1) / 2 : ℕ) : ℚ) = (j : ℚ) + ((j % 2 : ℕ) : ℚ) := by
    exact_mod_cast h
  linarith

theorem codegree_exponent_small (r t : ℚ) (j : ℕ) (hr : r ≠ 0) (hj : j ≤ 5) :
    codegreeExponent r t j = meanExponent r t - beta r * (j : ℚ) := by
  have hn : j ≤ 2 + (j + 1) / 2 := by omega
  have hQ : (j : ℚ) ≤ 2 + (((j + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hn
  have hmax : t - (((j + 1) / 2 : ℕ) : ℚ) ≤ t + 2 - (j : ℚ) := by linarith
  rw [codegreeExponent, max_eq_left hmax]
  calc
    _ = 2 - (t - beta r * (2 * t)) - beta r * (j : ℚ) := by ring
    _ = _ := by linarith [meanExponent_sub_beta_mul r t hr]

theorem codegree_exponent_paired (r t : ℚ) (j : ℕ) (hr : r ≠ 0) (hj : 4 ≤ j) :
    codegreeExponent r t j = ((j : ℚ) - 2 * t) / r - ((j % 2 : ℕ) : ℚ) / 2 := by
  have hn : 2 + (j + 1) / 2 ≤ j := by omega
  have hQ : 2 + (((j + 1) / 2 : ℕ) : ℚ) ≤ (j : ℚ) := by exact_mod_cast hn
  have hmax : t + 2 - (j : ℚ) ≤ t - (((j + 1) / 2 : ℕ) : ℚ) := by linarith
  rw [codegreeExponent, max_eq_right hmax, one_sub_beta r hr, ceilHalf_cast]
  simp only [div_eq_mul_inv]
  ring

theorem codegree_exponent_nonpos
    (r t : ℚ) (j : ℕ) (hr : 0 < r) (h4 : 4 ≤ j) (hj : (j : ℚ) ≤ 2 * t) :
    codegreeExponent r t j ≤ 0 := by
  rw [codegree_exponent_paired r t j hr.ne' h4]
  have hquot : ((j : ℚ) - 2 * t) / r ≤ 0 := by
    apply (div_le_iff₀ hr).2
    linarith
  have hparity : 0 ≤ ((j % 2 : ℕ) : ℚ) / 2 := by positivity
  linarith

/-- An integral proper overlap of size at least four saves a power of
at least 1/r after multiplying by the inclusion weight. -/
theorem codegree_exponent_proper
    (r : ℚ) (t j : ℕ) (hr : 0 < r) (h4 : 4 ≤ j) (hj : j < 2 * t) :
    codegreeExponent r (t : ℚ) j ≤ -(1 / r) := by
  rw [codegree_exponent_paired r (t : ℚ) j hr.ne' h4]
  have hJ : (j : ℚ) + 1 ≤ 2 * (t : ℚ) := by
    exact_mod_cast (show j + 1 ≤ 2 * t by omega)
  have hquot : ((j : ℚ) - 2 * (t : ℚ)) / r ≤ -1 / r := by
    apply (div_le_iff₀ hr).2
    rw [div_mul_cancel₀ _ hr.ne']
    linarith
  have hparity : 0 ≤ ((j % 2 : ℕ) : ℚ) / 2 := by positivity
  rw [neg_div] at hquot
  linarith

end ConicGaussianPowers
