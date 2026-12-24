import Mathlib

/-!
# T-7735 (R982): Imaginary Quadratic Order Norm Identity and Exact Minimum Non-Scalar Degree

Standalone Lean 4 + Mathlib formalization (`ECDLP/R982/OrderNorm.lean`, namespace `ECDLP.R982`):
Parameterizes negative discriminants by `k : ℤ` and `tau : ℤ` with `tau = 0 ∨ tau = 1` and
`Delta k tau = 4 * k + tau < 0` (so `k ≤ -1`). For an element `α = a + b * ω` in the imaginary
quadratic order `ℤ[ω]` (`ω = (tau + √Δ) / 2`, `ω² - tau * ω + (tau - Δ)/4 = 0`), defines the
integer norm `orderNorm k tau a b = a² + tau * a * b + (-k) * b²` (matching `(tau - Δ)/4 = -k`)
and proves:
1. Exact integer norm identity: `4 * orderNorm k tau a b = (2 * a + tau * b)² + b² * (-Delta k tau)`.
2. Integrality: `4 ∣ (tau - Delta k tau)` and `(tau - Delta k tau) / 4 = -k`, so the rational norm
   `a² + tau * a * b + b² * ((tau - Delta)/4)` is an exact integer equal to `orderNorm k tau a b`.
3. Non-scalar lower bound: for every `b ≠ 0`, `4 * orderNorm k tau a b ≥ -Delta k tau = |Delta k tau|`,
   hence `(orderNorm k tau a b : ℚ) ≥ |(Delta k tau : ℚ)| / 4`.
4. Exact minimum and attainment: `Int.ceil (|(Delta k tau : ℚ)| / 4) = -k`, attained at
   `(a, b) = (0, 1)` (`orderNorm k tau 0 1 = -k`), with `orderNorm k tau a b ≥ -k` for all `a`
   and `b ≠ 0`, plus the complete equality characterization:
   - for `tau = 0`: `orderNorm k 0 a b = -k ∧ b ≠ 0 ↔ a = 0 ∧ (b = 1 ∨ b = -1)` (2 minimizers),
   - for `tau = 1`: `orderNorm k 1 a b = -k ∧ b ≠ 0 ↔ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1)` (4 minimizers).
5. Degree-barrier corollary: if `|Delta k tau| > 4 * B`, then every non-scalar element (`b ≠ 0`)
   satisfies `orderNorm k tau a b > B`.
6. Bonus: exact norm multiplicativity `orderNorm k tau (orderMul ...) = orderNorm * orderNorm`
   and positive definiteness (`orderNorm k tau a b = 0 ↔ a = 0 ∧ b = 0`).
-/

namespace ECDLP.R982

/-- Negative discriminant parameterized by `k : ℤ` and `tau ∈ {0, 1}`: `Delta k tau = 4*k + tau`. -/
def Delta (k tau : ℤ) : ℤ :=
  4 * k + tau

/-- Integer norm `N(a, b) = a² + tau * a * b + (-k) * b²` of `a + b * ω` in the order of
discriminant `Delta k tau = 4 * k + tau` (where `(tau - Delta k tau) / 4 = -k`). -/
def orderNorm (k tau a b : ℤ) : ℤ :=
  a ^ 2 + tau * a * b + (-k) * b ^ 2

/-- Multiplication `(a₁ + b₁ ω)(a₂ + b₂ ω)` in `ℤ[ω]` using `ω² = tau * ω + k`. -/
def orderMul (k tau a₁ b₁ a₂ b₂ : ℤ) : ℤ × ℤ :=
  (a₁ * a₂ + k * b₁ * b₂, a₁ * b₂ + b₁ * a₂ + tau * b₁ * b₂)

/-- (2a) Exact divisibility and quotient: `4 ∣ (tau - Delta k tau)` and `(tau - Delta k tau) / 4 = -k`. -/
theorem tau_sub_delta_div_four (k tau : ℤ) :
    (4 : ℤ) ∣ (tau - Delta k tau) ∧ (tau - Delta k tau) / 4 = -k := by
  have heq : tau - Delta k tau = 4 * (-k) := by
    unfold Delta
    ring
  refine ⟨⟨-k, heq⟩, ?_⟩
  rw [heq]
  exact Int.mul_ediv_cancel_left (-k) (by norm_num)

/-- (2b) Exact agreement between the rational norm formula `a² + tau*a*b + b²*(tau - Δ)/4`
and the integer `orderNorm k tau a b`. -/
theorem orderNorm_rat_eq (k tau a b : ℤ) :
    (orderNorm k tau a b : ℚ) =
      (a : ℚ) ^ 2 + (tau : ℚ) * (a : ℚ) * (b : ℚ) +
        (b : ℚ) ^ 2 * (((tau : ℚ) - (Delta k tau : ℚ)) / 4) := by
  unfold orderNorm Delta
  push_cast
  ring

/-- (1) Exact integer norm identity for `tau ∈ {0, 1}`:
`4 * orderNorm k tau a b = (2 * a + tau * b)² + b² * (-Delta k tau)`. -/
theorem four_mul_orderNorm_eq (k tau a b : ℤ) (htau : tau = 0 ∨ tau = 1) :
    4 * orderNorm k tau a b = (2 * a + tau * b) ^ 2 + b ^ 2 * (-Delta k tau) := by
  rcases htau with rfl | rfl <;> (unfold orderNorm Delta; ring)

/-- Helper: when `tau ∈ {0, 1}` and `Delta k tau < 0`, we have `k ≤ -1` (equivalently `1 ≤ -k`). -/
theorem k_le_neg_one_of_delta_neg {k tau : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) : k ≤ -1 := by
  unfold Delta at hΔ
  rcases htau with rfl | rfl <;> omega

/-- Non-negativity of `orderNorm` for negative discriminants. -/
theorem orderNorm_nonneg {k tau a b : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) : 0 ≤ orderNorm k tau a b := by
  have h4 := four_mul_orderNorm_eq k tau a b htau
  have hsq1 : 0 ≤ (2 * a + tau * b) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ b ^ 2 := sq_nonneg _
  have hpos : 0 < -Delta k tau := by linarith
  have hmul : 0 ≤ b ^ 2 * (-Delta k tau) := mul_nonneg hsq2 (le_of_lt hpos)
  linarith

/-- Positive definiteness: for `Delta k tau < 0`, `orderNorm k tau a b = 0 ↔ a = 0 ∧ b = 0`. -/
theorem orderNorm_eq_zero_iff {k tau a b : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) :
    orderNorm k tau a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have h4 := four_mul_orderNorm_eq k tau a b htau
    rw [h0, mul_zero] at h4
    have hpos : 0 < -Delta k tau := by linarith
    have hsq1 : 0 ≤ (2 * a + tau * b) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ b ^ 2 := sq_nonneg _
    have hb2 : b ^ 2 = 0 := by nlinarith
    have hb : b = 0 := sq_eq_zero_iff.mp hb2
    rw [hb] at h4
    have ha2 : (2 * a) ^ 2 = 0 := by linarith
    have ha : a = 0 := by
      have : 2 * a = 0 := sq_eq_zero_iff.mp ha2
      omega
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    unfold orderNorm
    ring

/-- (3a) Exact integer lower bound for non-scalar elements (`b ≠ 0`):
`4 * orderNorm k tau a b ≥ -Delta k tau = |Delta k tau|`. -/
theorem four_mul_orderNorm_ge_neg_delta {k tau a b : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) (hb : b ≠ 0) :
    -Delta k tau ≤ 4 * orderNorm k tau a b := by
  have h4 := four_mul_orderNorm_eq k tau a b htau
  have hsq1 : 0 ≤ (2 * a + tau * b) ^ 2 := sq_nonneg _
  have hb2 : 1 ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb, sq_abs b]
  have hpos : 0 < -Delta k tau := by linarith
  nlinarith

/-- (3b) Rational lower bound `N(a, b) ≥ |Delta| / 4` for every non-scalar element `b ≠ 0`. -/
theorem orderNorm_ge_abs_delta_div_four {k tau a b : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) (hb : b ≠ 0) :
    |(Delta k tau : ℚ)| / 4 ≤ (orderNorm k tau a b : ℚ) := by
  have hΔQ : (Delta k tau : ℚ) < 0 := by exact_mod_cast hΔ
  rw [abs_of_neg hΔQ]
  have hint := four_mul_orderNorm_ge_neg_delta (a := a) htau hΔ hb
  have hQ : -(Delta k tau : ℚ) ≤ 4 * (orderNorm k tau a b : ℚ) := by exact_mod_cast hint
  linarith

/-- (4a) Exact ceiling identity: for `Delta k tau = 4*k + tau < 0` (`tau ∈ {0, 1}`),
`Int.ceil (|(Delta k tau : ℚ)| / 4) = -k`. -/
theorem ceil_abs_delta_div_four_eq (k tau : ℤ) (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) :
    Int.ceil (|(Delta k tau : ℚ)| / 4) = -k := by
  have hΔQ : (Delta k tau : ℚ) < 0 := by exact_mod_cast hΔ
  rw [abs_of_neg hΔQ, Int.ceil_eq_iff]
  unfold Delta
  push_cast
  rcases htau with rfl | rfl <;> constructor <;> linarith

/-- (4b) Every non-scalar element (`b ≠ 0`) has `orderNorm k tau a b ≥ -k = ceil(|Delta|/4)`. -/
theorem orderNorm_ge_ceil_of_nonscalar {k tau a b : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) (hb : b ≠ 0) :
    Int.ceil (|(Delta k tau : ℚ)| / 4) ≤ orderNorm k tau a b := by
  rw [ceil_abs_delta_div_four_eq k tau htau hΔ]
  have h4 := four_mul_orderNorm_ge_neg_delta (a := a) htau hΔ hb
  unfold Delta at h4
  rcases htau with rfl | rfl <;> omega

/-- (4c) Attainment at `(a, b) = (0, 1)`: `orderNorm k tau 0 1 = -k = ceil(|Delta|/4)`. -/
theorem orderNorm_attained_at_zero_one (k tau : ℤ) (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) :
    orderNorm k tau 0 1 = Int.ceil (|(Delta k tau : ℚ)| / 4) := by
  rw [ceil_abs_delta_div_four_eq k tau htau hΔ]
  unfold orderNorm
  ring

/-- (4d) Exact minimum characterization packaged: `ceil(|Delta|/4)` is attained by `(0, 1)`
and is a lower bound for all `(a, b)` with `b ≠ 0`. -/
theorem orderNorm_exact_minimum (k tau : ℤ) (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) :
    (∀ a b : ℤ, b ≠ 0 → Int.ceil (|(Delta k tau : ℚ)| / 4) ≤ orderNorm k tau a b) ∧
    (∃ a b : ℤ, b ≠ 0 ∧ orderNorm k tau a b = Int.ceil (|(Delta k tau : ℚ)| / 4)) := by
  refine ⟨fun a b hb => orderNorm_ge_ceil_of_nonscalar htau hΔ hb,
    ⟨0, 1, by norm_num, orderNorm_attained_at_zero_one k tau htau hΔ⟩⟩

/-- (4e) Complete equality characterization for `tau = 0` (`Delta = 4 * k < 0`):
a non-scalar element attains the minimum `-k` iff `a = 0` and `b = ±1`. -/
theorem orderNorm_eq_min_iff_tau_zero {k a b : ℤ} (hΔ : Delta k 0 < 0) (hb : b ≠ 0) :
    orderNorm k 0 a b = -k ↔ a = 0 ∧ (b = 1 ∨ b = -1) := by
  have hk : k ≤ -1 := k_le_neg_one_of_delta_neg (Or.inl rfl) hΔ
  constructor
  · intro heq
    have h4 := four_mul_orderNorm_eq k 0 a b (Or.inl rfl)
    rw [heq] at h4
    unfold Delta at h4
    have hdiff : (2 * a) ^ 2 + (b ^ 2 - 1) * (-4 * k) = 0 := by linarith
    have hb2_ge : 1 ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb, sq_abs b]
    have hneg4k : 0 < -4 * k := by omega
    have hb2_eq : b ^ 2 = 1 := by nlinarith [sq_nonneg (2 * a)]
    have ha2_eq : (2 * a) ^ 2 = 0 := by nlinarith
    have ha : a = 0 := by
      have : 2 * a = 0 := sq_eq_zero_iff.mp ha2_eq
      omega
    have hb_pm : b = 1 ∨ b = -1 := by
      have hfac : (b - 1) * (b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ⟨ha, hb_pm⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> (unfold orderNorm; ring)

/-- (4f) Complete equality characterization for `tau = 1` (`Delta = 4 * k + 1 < 0`):
a non-scalar element attains the minimum `-k` iff `(a, b) ∈ {(0, 1), (-1, 1), (0, -1), (1, -1)}`. -/
theorem orderNorm_eq_min_iff_tau_one {k a b : ℤ} (hΔ : Delta k 1 < 0) (hb : b ≠ 0) :
    orderNorm k 1 a b = -k ↔
      (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) := by
  have hk : k ≤ -1 := k_le_neg_one_of_delta_neg (Or.inr rfl) hΔ
  constructor
  · intro heq
    have h4 := four_mul_orderNorm_eq k 1 a b (Or.inr rfl)
    rw [heq] at h4
    unfold Delta at h4
    have hdiff : (2 * a + b) ^ 2 + (b ^ 2 - 1) * (-4 * k - 1) = 1 := by linarith
    have hpos : 3 ≤ -4 * k - 1 := by omega
    have hb2_ge : 1 ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb, sq_abs b]
    have hb2_eq : b ^ 2 = 1 := by nlinarith [sq_nonneg (2 * a + b)]
    have hsq1 : (2 * a + b) ^ 2 = 1 := by
      rw [hb2_eq] at hdiff
      linarith
    have hb_pm : b = 1 ∨ b = -1 := by
      have hfac : (b - 1) * (b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hlin_pm : 2 * a + b = 1 ∨ 2 * a + b = -1 := by
      have hfac : (2 * a + b - 1) * (2 * a + b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hb_pm with rfl | rfl <;> rcases hlin_pm with h1 | h2
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (unfold orderNorm; ring)

/-- (5) Degree-barrier corollary: if `|Delta k tau| > 4 * B`, then every non-scalar element
(`b ≠ 0`) of the order has norm/degree strictly greater than `B`. -/
theorem orderNorm_gt_of_abs_delta_gt {k tau a b B : ℤ} (htau : tau = 0 ∨ tau = 1)
    (hΔ : Delta k tau < 0) (hb : b ≠ 0) (hB : 4 * B < |Delta k tau|) :
    B < orderNorm k tau a b := by
  have habs : |Delta k tau| = -Delta k tau := abs_of_neg hΔ
  rw [habs] at hB
  have hge := four_mul_orderNorm_ge_neg_delta (a := a) htau hΔ hb
  omega

/-- (6) Bonus: exact multiplicativity of `orderNorm` under multiplication in `ℤ[ω]`. -/
theorem orderNorm_mul (k tau a₁ b₁ a₂ b₂ : ℤ) :
    let p := orderMul k tau a₁ b₁ a₂ b₂
    orderNorm k tau p.1 p.2 = orderNorm k tau a₁ b₁ * orderNorm k tau a₂ b₂ := by
  unfold orderMul orderNorm
  ring

end ECDLP.R982
