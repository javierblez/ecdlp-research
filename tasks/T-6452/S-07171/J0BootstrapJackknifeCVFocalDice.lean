import Mathlib.Tactic

/-!
# Bootstrap OOB, Jackknife Bias Removal, Cross-Validation, Focal Loss, and Dice Loss

Five resampling, validation, and imbalanced-loss theorems:
1. Bootstrap out-of-bag fraction (1 - 1/n)^n <= 1/2 for all n >= 1.
2. Jackknife linear estimator eliminates O(1/n) bias exactly for n >= 2.
3. K-fold cross-validation train/validation split sizes sum to n and ratio is (k-1)/k.
4. Focal loss modulating factor (1 - p)^gamma strictly down-weights easy examples.
5. Dice coefficient lies in [0, 1], Dice loss equals (fp + fn)/(2*tp + fp + fn), and 1 iff exact.
-/

namespace J0BootstrapJackknifeCVFocalDice

/-- Bootstrap out-of-bag probability (1 - 1/n)^n is bounded above by 1/2 for all n >= 1. -/
theorem bootstrap_oob_le_half {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (n : K)) ^ n ≤ 1 / 2 := by
  have hnp : (0 : K) < (n : K) := Nat.cast_pos.mpr (by omega)
  have hnne : (n : K) ≠ 0 := hnp.ne'
  have hsub : 0 ≤ 1 - 1 / (n : K) := by
    have : 1 / (n : K) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
    linarith
  have hbern : 2 ≤ (1 + 1 / (n : K)) ^ n := by
    have hge : (-2 : K) ≤ 1 / (n : K) := by
      have : (0 : K) ≤ 1 / (n : K) := by positivity
      linarith
    have hb := one_add_mul_le_pow hge n
    have hmul : (n : K) * (1 / (n : K)) = 1 := by field_simp [hnne]
    linarith
  have hprod_le : (1 - 1 / (n : K)) * (1 + 1 / (n : K)) ≤ 1 := by
    have : (1 - 1 / (n : K)) * (1 + 1 / (n : K)) = 1 - (1 / (n : K)) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (1 / (n : K))]
  have hpow_le : ((1 - 1 / (n : K)) * (1 + 1 / (n : K))) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg hsub (by positivity)) hprod_le
  rw [mul_pow] at hpow_le
  have hnn_pow : 0 ≤ (1 - 1 / (n : K)) ^ n := pow_nonneg hsub n
  nlinarith

/-- Jackknife bias-corrected estimator n*theta_hat - (n-1)*theta_bar removes O(1/n) bias exactly. -/
theorem jackknife_bias_elimination {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 2 ≤ n) (theta b : K) :
    let th := theta + b / (n : K)
    let tb := theta + b / ((n : K) - 1)
    (n : K) * th - ((n : K) - 1) * tb = theta := by
  dsimp only
  have h1 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (n : K) - 1 ≠ 0 := by
    intro h
    have hne : (n : ℕ) = 1 := by exact_mod_cast sub_eq_zero.mp h
    omega
  field_simp [h1, h2]
  ring

/-- K-fold cross-validation equal partition satisfies val + train = k*m and train/(k*m) = (k-1)/k. -/
theorem cross_validation_split {K : Type*} [Field K] [CharZero K]
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    m + (k - 1) * m = k * m ∧
      (((k - 1) * m : ℕ) : K) / ((k * m : ℕ) : K) = ((k : K) - 1) / (k : K) := by
  constructor
  · have : k = 1 + (k - 1) := by omega
    nlinarith
  · have hkm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkk : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    push_cast
    rw [hsub]
    field_simp [hkm, hkk]

/-- Focal loss factor (1 - p)^g <= 1 - p <= 1 down-weights easy high-confidence examples. -/
theorem focal_loss_downweight {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p loss : K) (g : ℕ) (hg : 1 ≤ g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ loss) :
    0 ≤ (1 - p) ^ g * loss ∧ (1 - p) ^ g * loss ≤ (1 - p) * loss ∧ (1 - p) * loss ≤ loss := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hpow : (1 - p) ^ g ≤ 1 - p := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [add_comm, pow_succ]
    have : (1 - p) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    nlinarith
  exact ⟨mul_nonneg (pow_nonneg hq0 g) hl, mul_le_mul_of_nonneg_right hpow hl, by nlinarith⟩

/-- Dice coefficient in [0, 1], Dice loss complement, and unit value iff fp = fn = 0. -/
theorem dice_loss_f1_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (tp fp fn : K) (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn)
    (hden : 0 < 2 * tp + fp + fn) :
    let dice := (2 * tp) / (2 * tp + fp + fn)
    0 ≤ dice ∧ dice ≤ 1 ∧ 1 - dice = (fp + fn) / (2 * tp + fp + fn) ∧
      (dice = 1 ↔ fp = 0 ∧ fn = 0) := by
  dsimp only
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith), ?_, ?_⟩
  · field_simp [hden.ne']
    ring
  · rw [div_eq_one_iff_eq hden.ne']
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; ring

end J0BootstrapJackknifeCVFocalDice
