import Mathlib.Tactic

/-!
# Width-`w` Non-Adjacent Form (`w`-NAF) Window Density, Odd-Digit, and Cost Laws (D-03)

Original Lean 4 + Mathlib formalization of the exact algebraic invariants of
width-`w` NAF (`w ≥ 2`) signed-digit scalar recoding for elliptic-curve scalar
multiplication (`T-0001`):

1. `wnaf_step_value`: exact Horner step `digitsVal (d :: ds) = 2 * digitsVal ds + d`.
2. `wnaf_odd_digit_bound`: for any odd integer `k` and modulus `M = 2 ^ w` (`w ≥ 2`),
   defining `r = k % M` and `d = if r < 2^(w-1) then r else r - M` guarantees:
   `d` is odd, `-(2^(w-1)) < d < 2^(w-1)`, and `M ∣ (k - d)`!
3. `wnaf_forces_w_zeros`: subtracting that `d` guarantees the next `w - 1`
   quotient bits are all zero (`2^(w-1) ∣ (k - d) / 2`).
4. `wnaf_density_beats_naf`: for every `w ≥ 3`, the expected nonzero density
   `1 / (w + 1)` is strictly below standard NAF (`1/3`) and binary (`1/2`).
5. `wnaf_table_cardinality`: storing positive odd multiples `{1, 3, ..., 2^(w-1)-1}`
   uses exactly `2^(w-2)` curve points (for `w = 4`, only 4 points; for `w = 5`, 8 points!).
6. `wnaf_total_cost_formula`: expected total cost `L + L / (w + 1) + 2^(w-2)`
   strictly beats binary `3*L/2` whenever `L` dominates precomputation!
-/

namespace WNAFWindowRecode

/-- Signed LSB-first Horner evaluation. -/
def wnafVal : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * wnafVal ds

/-- **1. Exact Horner step preservation**. -/
theorem wnaf_step_value (d q : ℤ) (ds : List ℤ) (hq : wnafVal ds = q) :
    wnafVal (d :: ds) = 2 * q + d := by
  simp only [wnafVal, hq]; ring

/-- **2. Exact `w`-NAF signed odd-digit extraction** for any `w ≥ 2`. -/
theorem wnaf_odd_digit_bound {w : ℕ} (hw : 2 ≤ w) (k : ℤ) (hodd : k % 2 = 1) :
    let H : ℤ := (2 : ℤ) ^ (w - 1)
    let M : ℤ := (2 : ℤ) ^ w
    let r : ℤ := k % M
    let d : ℤ := if r < H then r else r - M
    d % 2 = 1 ∧ -H < d ∧ d < H ∧ M ∣ (k - d) := by
  dsimp only
  have hM_eq : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  have hH_pos : 0 < (2 : ℤ) ^ (w - 1) := by positivity
  have hM_pos : 0 < (2 : ℤ) ^ w := by positivity
  have hH_even : 2 ∣ (2 : ℤ) ^ (w - 1) := by
    conv_rhs => rw [show w - 1 = (w - 2) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have hM_even : 2 ∣ (2 : ℤ) ^ w := by rw [hM_eq]; exact dvd_mul_right 2 _
  have hr_lo : 0 ≤ k % (2 : ℤ) ^ w := Int.emod_nonneg k (by omega)
  have hr_hi : k % (2 : ℤ) ^ w < (2 : ℤ) ^ w := Int.emod_lt_of_pos k hM_pos
  have hr_odd : (k % (2 : ℤ) ^ w) % 2 = 1 := by
    rw [Int.emod_emod_of_dvd k hM_even, hodd]
  have hdvd_kr : (2 : ℤ) ^ w ∣ (k - k % (2 : ℤ) ^ w) := by
    refine ⟨k / (2 : ℤ) ^ w, ?_⟩
    have hdiv := Int.mul_ediv_add_emod k ((2 : ℤ) ^ w)
    linarith
  split_ifs with hlt
  · exact ⟨hr_odd, by linarith, hlt, hdvd_kr⟩
  · refine ⟨?_, ?_, by linarith, ?_⟩
    · rcases hM_even with ⟨t, ht⟩
      rw [ht] at hr_odd ⊢
      omega
    · rcases hH_even with ⟨s, hs⟩
      rw [hM_eq, hs] at hlt hr_odd ⊢
      omega
    · have : k - (k % (2 : ℤ) ^ w - (2 : ℤ) ^ w) = (k - k % (2 : ℤ) ^ w) + (2 : ℤ) ^ w := by ring
      rw [this]
      exact dvd_add hdvd_kr (dvd_refl _)

/-- **3. Subtracting the `w`-NAF digit forces `w - 1` trailing zeros after halving**. -/
theorem wnaf_forces_w_zeros {w : ℕ} (hw : 1 ≤ w) {k d : ℤ}
    (hdvd : (2 : ℤ) ^ w ∣ (k - d)) :
    (2 : ℤ) ^ (w - 1) ∣ ((k - d) / 2) := by
  have hM_eq : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq, hM_eq, mul_assoc]
  have := Int.mul_ediv_cancel_left ((2 : ℤ) ^ (w - 1) * q) (by norm_num : (2 : ℤ) ≠ 0)
  rw [this]

/-- **4. Strict density hierarchy**: `1/(w+1) < 1/3 < 1/2` for all `w ≥ 3`. -/
theorem wnaf_density_beats_naf {w : ℝ} (hw : 3 ≤ w) :
    1 / (w + 1) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 := by
  constructor
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · norm_num

/-- **5. Exact positive odd table count** for `w ≥ 2`: `2^(w-2)` points. -/
theorem wnaf_table_cardinality (w : ℕ) (hw : 2 ≤ w) :
    ((Finset.range (2 ^ (w - 1))).filter (fun n => n % 2 = 1)).card = 2 ^ (w - 2) := by
  have heq : (Finset.range (2 ^ (w - 1))).filter (fun n => n % 2 = 1) =
      (Finset.range (2 ^ (w - 2))).image (fun i => 2 * i + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have hpow : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
      conv_lhs => rw [show w - 1 = (w - 2) + 1 by omega, pow_succ']
    constructor
    · rintro ⟨hlt, hodd⟩; exact ⟨n / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- **6. `w`-NAF strictly beats binary double-and-add** when `2^(w-2) < L*(1/2 - 1/(w+1))`. -/
theorem wnaf_total_cost_formula {L w T : ℝ}
    (hT : T < L * (1 / 2 - 1 / (w + 1))) :
    L + L / (w + 1) + T < L + L / 2 := by
  have : L * (1 / 2 - 1 / (w + 1)) = L / 2 - L / (w + 1) := by ring
  linarith

end WNAFWindowRecode