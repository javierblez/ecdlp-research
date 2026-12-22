import Mathlib

namespace ECDLP.R349J0

/-- Dwork-Honda unit-root extraction from Level-2 Atkin-Swinnerton-Dyer congruences.

Given integers `p, t, c1, c2, alpha` with `p` and `t` coprime, `c1 ≡ t (mod p)`,
`c2 - t*c1 + p ≡ 0 (mod p^2)`, and `c1*alpha ≡ c2 (mod p^2)`, the quotient
`alpha = c2 / c1 (mod p^2)` satisfies `alpha ≡ t (mod p)` and
`alpha^2 - t*alpha + p ≡ 0 (mod p^2)`. -/
theorem H2 (p t c1 c2 alpha : ℤ)
    (hcop : IsCoprime p t)
    (h1 : p ∣ (c1 - t))
    (h2 : p ^ 2 ∣ (c2 - t * c1 + p))
    (h3 : p ^ 2 ∣ (c1 * alpha - c2)) :
    p ∣ (alpha - t) ∧ p ^ 2 ∣ (alpha ^ 2 - t * alpha + p) := by
  -- Write c1 = t + p*u from p | (c1 - t).
  obtain ⟨u, hu⟩ := h1
  have hc1 : c1 = t + p * u := by linarith
  -- Show IsCoprime p c1 using the explicit Bezout relation for p and t.
  have hcop1 : IsCoprime p c1 := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a - b * u, b, ?_⟩
    have : c1 = t + p * u := hc1
    rw [this]
    have h' : a * p + b * t = 1 := hab
    linear_combination h'
  -- Reduce both level-2 congruences modulo p.
  have h2' : p ∣ (c2 - t * c1 + p) := dvd_trans (by exact ⟨p, by ring⟩) h2
  have h3' : p ∣ (c1 * alpha - c2) := dvd_trans (by exact ⟨p, by ring⟩) h3
  have hsum : p ∣ (c1 * alpha - c2) + (c2 - t * c1 + p) := dvd_add h3' h2'
  have hsum' : p ∣ c1 * (alpha - t) + p := by
    have heq : (c1 * alpha - c2) + (c2 - t * c1 + p) = c1 * (alpha - t) + p := by ring
    rwa [heq] at hsum
  have hmul : p ∣ c1 * (alpha - t) := by
    obtain ⟨w, hw⟩ := hsum'
    refine ⟨w - 1, ?_⟩
    linarith
  -- Cancel c1 via coprimality to obtain alpha ≡ t (mod p).
  have hpa : p ∣ (alpha - t) := by
    obtain ⟨a, b, hab⟩ := hcop1
    obtain ⟨w, hw⟩ := hmul
    refine ⟨a * (alpha - t) + b * w, ?_⟩
    have h' : a * p + b * c1 = 1 := hab
    have hw' : c1 * (alpha - t) = p * w := hw
    linear_combination -((alpha - t) * h' - b * hw')
  refine ⟨hpa, ?_⟩
  -- Write alpha = t + p*s from p | (alpha - t).
  obtain ⟨s, hs⟩ := hpa
  have halpha : alpha = t + p * s := by linarith
  -- Combine the two level-2 congruences.
  have hsum2 : p ^ 2 ∣ (c1 * alpha - c2) + (c2 - t * c1 + p) := dvd_add h3 h2
  have heq2 : (c1 * alpha - c2) + (c2 - t * c1 + p) = c1 * (alpha - t) + p := by ring
  rw [heq2] at hsum2
  have hexpr : c1 * (alpha - t) + p = p * (t * s + 1) + p ^ 2 * (u * s) := by
    rw [hc1, halpha]
    ring
  rw [hexpr] at hsum2
  have hp2mid : p ^ 2 ∣ p * (t * s + 1) := by
    have hsecond : p ^ 2 ∣ p ^ 2 * (u * s) := ⟨u * s, rfl⟩
    obtain ⟨w, hw⟩ := hsum2
    obtain ⟨z, hz⟩ := hsecond
    refine ⟨w - z, ?_⟩
    linear_combination hw - hz
  -- Handle p = 0 separately, otherwise cancel one factor of p.
  by_cases hp : p = 0
  · subst hp
    have hat : alpha - t = 0 := by
      rw [hs]
      ring
    have halpha_t : alpha = t := by linarith
    rw [halpha_t]
    have hz : t ^ 2 - t * t + 0 = 0 := by ring
    rw [hz]
    exact dvd_zero _
  · have hts : p ∣ (t * s + 1) := by
      obtain ⟨w, hw⟩ := hp2mid
      have hp0 : p ≠ 0 := hp
      have hstep : p * (t * s + 1) = p * (p * w) := by
        rw [hw]
        ring
      have hcancel : t * s + 1 = p * w := mul_left_cancel₀ hp0 hstep
      exact ⟨w, hcancel⟩
    obtain ⟨q, hq⟩ := hts
    have hfinal : alpha ^ 2 - t * alpha + p = p ^ 2 * (q + s ^ 2) := by
      rw [halpha]
      linear_combination p * hq
    rw [hfinal]
    exact ⟨q + s ^ 2, rfl⟩

end ECDLP.R349J0
