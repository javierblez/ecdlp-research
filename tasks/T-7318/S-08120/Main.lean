import Mathlib
namespace ECDLP
namespace R350J0
theorem shifted_cornacchia {t v p r : ℤ} (hp : 4 * p = t ^ 2 + 3 * v ^ 2)
    (hr : r = p + 1 - t) : (t - 2) ^ 2 + 3 * v ^ 2 = 4 * r := by
  rw [hr]
  linarith
theorem short_residue_eq {k : ℕ} {c t p r s : ℤ} (hp : p = 2 ^ k - c)
    (hr : r = p + 1 - t) (hs : s = c + t - 1) : r = 2 ^ k - s := by
  linarith
theorem short_residue_dvd {k : ℕ} {c t p r s : ℤ} (hp : p = 2 ^ k - c)
    (hr : r = p + 1 - t) (hs : s = c + t - 1) : r ∣ 2 ^ k - s :=
  ⟨1, by linarith [short_residue_eq hp hr hs]⟩
theorem H1 {k : ℕ} {c t v p r s : ℤ}
    (hp : p = 2 ^ k - c) (hcorn : 4 * p = t ^ 2 + 3 * v ^ 2)
    (hr : r = p + 1 - t) (hs : s = c + t - 1) :
    ((t - 2) ^ 2 + 3 * v ^ 2 = 4 * r) ∧ (r = 2 ^ k - s) ∧ (r ∣ 2 ^ k - s) :=
  ⟨shifted_cornacchia hcorn hr, short_residue_eq hp hr hs, short_residue_dvd hp hr hs⟩
theorem abs_le_two_sqrt {t p : ℝ} (hp : 0 ≤ p) (ht : t ^ 2 ≤ 4 * p) :
    |t| ≤ 2 * Real.sqrt p := by
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have h1 : |t| ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
    rw [sq_abs]
    nlinarith [hsp, ht]
  have h2 : 0 ≤ 2 * Real.sqrt p := by positivity
  have h3 : 0 ≤ |t| := abs_nonneg t
  nlinarith [h1, h2, h3]
theorem s_sq_le_bound {c t s p : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ c)
    (ht : t ^ 2 ≤ 4 * p) (hs : s = c + t - 1) :
    s ^ 2 ≤ (|c| + 2 * Real.sqrt p) ^ 2 := by
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have habs : |t| ≤ 2 * Real.sqrt p := abs_le_two_sqrt hp ht
  have htlo : -(2 * Real.sqrt p) ≤ t := (abs_le.mp habs).1
  have hthi : t ≤ 2 * Real.sqrt p := (abs_le.mp habs).2
  have hcabs : |c| = c := abs_of_pos (by linarith)
  rw [hcabs, hs]
  have hprod : 0 ≤ (2 * Real.sqrt p - t + 1) * (2 * c + 2 * Real.sqrt p + t - 1) := by
    apply mul_nonneg
    · linarith
    · linarith
  nlinarith [hprod, hsp, sq_nonneg (Real.sqrt p), ht]
theorem s_add_one_sub_c_sq_le {c t s p : ℝ} (hs : s = c + t - 1)
    (ht : t ^ 2 ≤ 4 * p) : (s + 1 - c) ^ 2 ≤ 4 * p := by
  have h : s + 1 - c = t := by linarith
  rw [h]
  exact ht
theorem abs_s_le {c t s p : ℝ} (hp : 0 ≤ p) (ht : t ^ 2 ≤ 4 * p)
    (hs : s = c + t - 1) : |s| ≤ |c| + 2 * Real.sqrt p + 1 := by
  have habs : |t| ≤ 2 * Real.sqrt p := abs_le_two_sqrt hp ht
  have h1 : |s| = |c + t - 1| := by rw [hs]
  have h2 : |c + t - 1| ≤ |c + t| + 1 := by
    have := abs_sub (c + t) 1
    simpa [sub_eq_add_neg, abs_one] using this
  have h3 : |c + t| ≤ |c| + |t| := abs_add_le c t
  linarith
theorem uniform_ratio_bound {c t s p r C : ℝ} (hp : 4 ≤ p) (hC : 0 ≤ C)
    (hc : |c| ≤ C) (ht : t ^ 2 ≤ 4 * p) (hr : r = p + 1 - t) (hs : s = c + t - 1) :
    |s| / Real.sqrt r ≤ 2 * (C + 3) := by
  have hp0 : 0 ≤ p := by linarith
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsp2 : 2 ≤ Real.sqrt p := by
    have h4 : (2 : ℝ) ^ 2 ≤ p := by norm_num; linarith
    have := Real.sqrt_le_sqrt h4
    simpa using this
  have hspos : 0 < Real.sqrt p := by linarith
  have habs : |t| ≤ 2 * Real.sqrt p := abs_le_two_sqrt hp0 ht
  have ht_hi : t ≤ 2 * Real.sqrt p := (abs_le.mp habs).2
  have hrpos : 0 < r := by
    rw [hr]
    nlinarith [hsp, ht_hi, hspos]
  have hr_ge : p / 4 ≤ r := by
    rw [hr]
    have hfac : 0 ≤ (3 * Real.sqrt p - 2) * (Real.sqrt p - 2) := by
      apply mul_nonneg <;> linarith
    nlinarith [hsp, ht_hi, hfac]
  have hroot_ge : Real.sqrt p / 2 ≤ Real.sqrt r := by
    have hsq : (Real.sqrt p / 2) ^ 2 ≤ (Real.sqrt r) ^ 2 := by
      have hp4 : (Real.sqrt p / 2) ^ 2 = p / 4 := by
        rw [div_pow, hsp]
        norm_num
      rw [hp4, Real.sq_sqrt (by linarith : 0 ≤ r)]
      exact hr_ge
    have h1 : 0 ≤ Real.sqrt p / 2 := by positivity
    have h2 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    nlinarith [hsq, h1, h2, sq_nonneg (Real.sqrt r - Real.sqrt p / 2)]
  have hs_abs : |s| ≤ C + 3 * Real.sqrt p := by
    have h := abs_s_le hp0 ht hs
    have h1 : (1 : ℝ) ≤ Real.sqrt p := by linarith
    linarith
  have hsqrtr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  rw [div_le_iff₀ hsqrtr_pos]
  have hcoef : 0 ≤ 2 * (C + 3) := by linarith
  have hstep : 2 * (C + 3) * (Real.sqrt p / 2) ≤ 2 * (C + 3) * Real.sqrt r :=
    mul_le_mul_of_nonneg_left hroot_ge hcoef
  have hmul : 2 * (C + 3) * (Real.sqrt p / 2) = (C + 3) * Real.sqrt p := by ring
  have hCs : C + 3 * Real.sqrt p ≤ (C + 3) * Real.sqrt p := by
    nlinarith [hC, hsp2, mul_nonneg hC (by linarith : 0 ≤ Real.sqrt p - 1)]
  linarith
end R350J0
end ECDLP
