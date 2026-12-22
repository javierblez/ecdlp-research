import Mathlib

namespace ECDLP.R319

theorem H1 (W m a : ℤ) : 4 * a * W * m ^ 2 ≤ (W + a * m ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (W - a * m ^ 2)]

theorem H2 (S M D : ℤ) : 4 * S * M * D ≤ (S + M * D) ^ 2 := by
  nlinarith [sq_nonneg (S - M * D)]

theorem H3 (a W S M D : ℤ) (hS : 0 ≤ S) (hM : 0 < M) (hD : 0 < D)
    (hSW : 4 * a * W ≤ S ^ 2) : 64 * a * W * M ^ 2 * D ^ 2 ≤ (S + M * D) ^ 4 := by
  have hX : 0 < M * D := mul_pos hM hD
  have h2 := H2 S M D
  have h0 : 0 ≤ 4 * S * M * D := by
    have : 0 ≤ S * (M * D) := mul_nonneg hS hX.le
    nlinarith
  have h4 : (4 * S * M * D) ^ 2 ≤ ((S + M * D) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h2 2
  have h5 : 64 * a * W * M ^ 2 * D ^ 2 ≤ (4 * S * M * D) ^ 2 := by
    have hm : 0 ≤ (M * D) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hSW hm]
  calc 64 * a * W * M ^ 2 * D ^ 2 ≤ (4 * S * M * D) ^ 2 := h5
    _ ≤ ((S + M * D) ^ 2) ^ 2 := h4
    _ = (S + M * D) ^ 4 := by ring

theorem main (a W m S M D : ℤ) (hS : 0 ≤ S) (hM : 0 < M) (hD : 0 < D)
    (hSW : 4 * a * W ≤ S ^ 2) :
    4 * a * W * m ^ 2 ≤ (W + a * m ^ 2) ^ 2 ∧ 4 * S * M * D ≤ (S + M * D) ^ 2 ∧
      64 * a * W * M ^ 2 * D ^ 2 ≤ (S + M * D) ^ 4 :=
  ⟨H1 W m a, H2 S M D, H3 a W S M D hS hM hD hSW⟩

end ECDLP.R319
