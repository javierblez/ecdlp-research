import Mathlib

namespace ECDLP.R1104

/-- Pohlig-Hellman Largest-Prime-Factor Floor:
    For any composite subgroup order N = q·m (q ≥ 2, m ≥ 1), if the q-subgroup stage
    requires work w_q with w_q² ≥ q and total Pohlig-Hellman work satisfies W_PH ≥ w_q,
    then W_PH² ≥ q. -/
theorem H1_largest_prime_factor_floor
  (q m : ℕ) (hq : q ≥ 2) (hm : m ≥ 1)
  (wq W_PH : ℕ) (hwq : wq * wq ≥ q) (hW : W_PH ≥ wq) :
  W_PH * W_PH ≥ q := by
  have h₁ : W_PH * W_PH ≥ wq * wq := by
    have h₂ : W_PH ≥ wq := hW
    -- Use the fact that if a ≥ b then a*a ≥ b*b for natural numbers
    have h₃ : W_PH * W_PH ≥ wq * wq := by
      cases' le_iff_exists_add.mp h₂ with k hk
      simp [hk, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]
      <;> ring_nf at *
      <;>
      (try omega) <;>
      (try nlinarith) <;>
      (try
        {
          cases k <;> simp_all [Nat.mul_succ, Nat.add_assoc]
          <;> ring_nf at * <;> nlinarith
        }) <;>
      (try positivity)
    exact h₃
  have h₂ : wq * wq ≥ q := hwq
  have h₃ : W_PH * W_PH ≥ q := by
    calc
      W_PH * W_PH ≥ wq * wq := h₁
      _ ≥ q := h₂
  exact h₃

/-- Pohlig-Hellman Prime-Power Stage Floor:
    For a prime-power subgroup of order q^e (e ≥ 1) with e sequential lifting stages
    each costing at least w_q (w_q² ≥ q) and total work W_pp ≥ e·w_q,
    then W_pp² ≥ e²·q. -/
theorem H1_prime_power_floor
  (q e : ℕ) (hq : q ≥ 1) (he : e ≥ 1)
  (wq W_pp : ℕ) (hwq : wq * wq ≥ q) (hW : W_pp ≥ e * wq) :
  W_pp * W_pp ≥ e * e * q := by
  have h₁ : W_pp * W_pp ≥ (e * wq) * (e * wq) := by
    have h₂ : W_pp ≥ e * wq := hW
    -- Use the fact that if a ≥ b then a*a ≥ b*b for natural numbers
    have h₃ : W_pp * W_pp ≥ (e * wq) * (e * wq) := by
      cases' le_iff_exists_add.mp h₂ with k hk
      simp [hk, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]
      <;> ring_nf at *
      <;>
      (try omega) <;>
      (try nlinarith) <;>
      (try
        {
          cases k <;> simp_all [Nat.mul_succ, Nat.add_assoc]
          <;> ring_nf at * <;> nlinarith
        }) <;>
      (try positivity)
    exact h₃
  have h₂ : (e * wq) * (e * wq) = e * e * (wq * wq) := by
    ring
  have h₃ : e * e * (wq * wq) ≥ e * e * q := by
    have h₄ : wq * wq ≥ q := hwq
    -- Since wq * wq ≥ q, we can write wq * wq = q + k for some k
    have h₅ : ∃ k : ℕ, wq * wq = q + k := by
      use wq * wq - q
      have h₆ : q ≤ wq * wq := h₄
      have h₇ : q + (wq * wq - q) = wq * wq := by
        rw [Nat.add_comm]
        <;> omega
      omega
    obtain ⟨k, hk⟩ := h₅
    have h₆ : e * e * (wq * wq) = e * e * (q + k) := by rw [hk]
    have h₇ : e * e * (q + k) = e * e * q + e * e * k := by
      ring
    have h₈ : e * e * (wq * wq) = e * e * q + e * e * k := by
      rw [h₆, h₇]
    have h₉ : e * e * q + e * e * k ≥ e * e * q := by
      have h₁₀ : e * e * k ≥ 0 := by positivity
      omega
    have h₁₀ : e * e * (wq * wq) ≥ e * e * q := by
      linarith
    exact h₁₀
  have h₄ : W_pp * W_pp ≥ e * e * q := by
    calc
      W_pp * W_pp ≥ (e * wq) * (e * wq) := h₁
      _ = e * e * (wq * wq) := by rw [h₂]
      _ ≥ e * e * q := h₃
  exact h₄

end ECDLP.R1104