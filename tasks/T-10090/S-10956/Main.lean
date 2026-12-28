import Mathlib
import Mathlib.Tactic

open Int

/- Eisenstein norm divisibility and lower bound on the j=0 GLV kernel lattice.

For any prime `r` and integer `λ` with `r ∣ (λ² + λ + 1)`, every `(u, v) ∈ ℤ²`
with `r ∣ (u + v·λ)` satisfies `r ∣ (u² - uv + v²)`, and whenever `(u, v) ≠ (0, 0)`,
`r ≤ 2(u² + v²)`, i.e. `‖(u, v)‖₂ ≥ √(r/2)`.

This is the algebraic heart of the GLV two-dimensional Eisenstein kernel lattice
barrier for `j = 0` CM curves `E_b/𝔽_p : y² = x³ + b` with `φ² + φ + 1 = 0`. -/

/- Key identity:
    u² - uv + v² = (u + v·λ)·(u - v·λ - v) + v²·(λ² + λ + 1).
  Hence any `r` dividing both `u + v·λ` and `λ² + λ + 1` divides the norm. -/
theorem eisenstein_norm_identity (r lam u v : ℤ) :
    u ^ 2 - u * v + v ^ 2 = (u + v * lam) * (u - v * lam - v) + v ^ 2 * (lam ^ 2 + lam + 1) := by
  ring

/-- Divisibility lemma: `r ∣ (λ² + λ + 1)` and `r ∣ (u + v·λ)` imply `r ∣ (u² - uv + v²)`. -/
theorem eisenstein_norm_divisibility {r lam u v : ℤ}
    (hr : r ∣ lam ^ 2 + lam + 1) (hu : r ∣ u + v * lam) :
    r ∣ u ^ 2 - u * v + v ^ 2 := by
  have h : u ^ 2 - u * v + v ^ 2 = (u + v * lam) * (u - v * lam - v) + v ^ 2 * (lam ^ 2 + lam + 1) := by
    ring
  rw [h]
  -- `r` divides `(u + v·λ)·(u - v·λ - v)` because `r ∣ (u + v·λ)`.
  have h₁ : r ∣ (u + v * lam) * (u - v * lam - v) := dvd_mul_of_dvd_left hu _
  -- `r` divides `v²·(λ² + λ + 1)` because `r ∣ (λ² + λ + 1)`.
  have h₂ : r ∣ v ^ 2 * (lam ^ 2 + lam + 1) := dvd_mul_of_dvd_right hr _
  -- `r` divides the sum.
  exact dvd_add h₁ h₂

/-- The norm `u² - uv + v²` is nonnegative for all integers `u, v`. -/
theorem eisenstein_norm_nonneg (u v : ℤ) : 0 ≤ u ^ 2 - u * v + v ^ 2 := by
  have h : 4 * (u ^ 2 - u * v + v ^ 2) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by ring
  have h₁ : 0 ≤ (2 * u - v) ^ 2 + 3 * v ^ 2 := by positivity
  have h₂ : 0 ≤ 4 * (u ^ 2 - u * v + v ^ 2) := by linarith
  -- For an integer `x`, `4 * x ≥ 0` implies `x ≥ 0` (otherwise `x ≤ -1` and `4 * x ≤ -4`).
  by_contra h₃
  have h₄ : u ^ 2 - u * v + v ^ 2 < 0 := by linarith
  have h₅ : u ^ 2 - u * v + v ^ 2 ≤ -1 := by linarith
  have h₆ : 4 * (u ^ 2 - u * v + v ^ 2) ≤ -4 := by linarith
  linarith

/-- The norm is zero iff `u = 0 ∧ v = 0`. -/
theorem eisenstein_norm_eq_zero_iff (u v : ℤ) : u ^ 2 - u * v + v ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · -- (⇒) norm = 0 forces u = v = 0.
    intro h
    have h₁ : (2 * u - v) ^ 2 + 3 * v ^ 2 = 0 := by
      have h₁₁ : 4 * (u ^ 2 - u * v + v ^ 2) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by ring
      rw [h] at h₁₁
      linarith
    have h₂ : (2 * u - v) ^ 2 = 0 := by nlinarith [sq_nonneg v]
    have h₃ : 3 * v ^ 2 = 0 := by nlinarith [sq_nonneg (2 * u - v)]
    have h₄ : v = 0 := by
      have h₄₁ : v ^ 2 = 0 := by linarith
      nlinarith
    have h₅ : 2 * u - v = 0 := by
      have h₅₁ : (2 * u - v) ^ 2 = 0 := h₂
      nlinarith
    have h₆ : u = 0 := by linarith
    exact ⟨h₆, h₄⟩
  · -- (⇐) u = v = 0 gives norm = 0.
    intro h
    rw [h.1, h.2]
    <;> norm_num

/-- For nonzero `(u, v)`, the norm is strictly positive. -/
theorem eisenstein_norm_pos {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u ^ 2 - u * v + v ^ 2 := by
  have h₁ : 0 ≤ u ^ 2 - u * v + v ^ 2 := eisenstein_norm_nonneg u v
  have h₂ : u ^ 2 - u * v + v ^ 2 ≠ 0 := by
    intro h₃
    have h₄ : u = 0 ∧ v = 0 := by
      rw [eisenstein_norm_eq_zero_iff] at h₃
      exact h₃
    cases' h₄ with h₄₁ h₄₂
    cases' h with h₄ <;> simp_all [h₄₁, h₄₂]
  exact lt_of_le_of_ne h₁ (by intro h₅; apply h₂; linarith)

/-- The norm is bounded above by twice the squared Euclidean norm:
    u² - uv + v² ≤ 2(u² + v²), since `2(u² + v²) - (u² - uv + v²) = (u + v)² ≥ 0`. -/
theorem eisenstein_norm_le_twice_sum_sq (u v : ℤ) :
    u ^ 2 - u * v + v ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u + v)]

/-- Combined GLV kernel lower bound. For a positive `r` (e.g. a prime) with
  `r ∣ (λ² + λ + 1)` and `r ∣ (u + v·λ)`, every nonzero kernel vector satisfies
  `r ≤ u² - uv + v² ≤ 2(u² + v²)`, hence `r ≤ 2(u² + v²)`. -/
theorem eisenstein_glv_kernel_lower_bound {r lam u v : ℤ}
    (hrpos : 0 < r) (hr : r ∣ lam ^ 2 + lam + 1) (hu : r ∣ u + v * lam)
    (hnz : u ≠ 0 ∨ v ≠ 0) :
    (r : ℤ) ≤ 2 * (u ^ 2 + v ^ 2) := by
  have h₁ : r ∣ u ^ 2 - u * v + v ^ 2 := eisenstein_norm_divisibility hr hu
  have h₂ : 0 < u ^ 2 - u * v + v ^ 2 := eisenstein_norm_pos hnz
  -- Since `r ∣ n` with `n > 0` and `r > 0`, write `n = r·k`; then `k > 0`, so `k ≥ 1` and `n ≥ r`.
  have h₃ : (r : ℤ) ≤ u ^ 2 - u * v + v ^ 2 := by
    obtain ⟨k, hk⟩ := h₁
    have h₄ : u ^ 2 - u * v + v ^ 2 = r * k := by linarith
    have h₅ : 0 < r * k := by linarith
    have h₆ : 0 < k := by
      by_contra h₆₁
      have h₆₂ : k ≤ 0 := by linarith
      have h₆₃ : r * k ≤ 0 := by
        nlinarith [hrpos]
      linarith
    have h₇ : (1 : ℤ) ≤ k := by linarith
    have h₈ : r ≤ r * k := by
      nlinarith [hrpos]
    linarith
  have h₄ : u ^ 2 - u * v + v ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := eisenstein_norm_le_twice_sum_sq u v
  linarith
