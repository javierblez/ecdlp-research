-- T-9499: Formalize Crandall folding commutation with $j = 0$ $\beta$-orbit cube $x^3 \pmod p$ (`ECDLP.R973J0.H3`)
--
-- Let p, M, c, ω, q, r ∈ ℤ satisfy p = M - c and p ∣ (ω² + ω + 1).
-- Prove in Lean 4 (matching `ECDLP.R973J0.H3` with no `sorry` or custom axioms) that:
--   1. p ∣ (ω³ - 1);
--   2. p ∣ ((ω(qM + r))³ - (qc + r)³).
--
-- Standalone zero-sorry Lean 4 + Mathlib module. Only standard axioms.
-- No `sorry`, `admit`, `axiom`, `native_decide`, or `#command`.

import Mathlib

namespace ECDLP.R973J0

theorem H3_cube_commutation {p M c ω q r : ℤ}
    (hp : p = M - c)
    (hw : p ∣ ω ^ 2 + ω + 1) :
    (p ∣ ω ^ 3 - 1) ∧ (p ∣ (ω * (q * M + r)) ^ 3 - (q * c + r) ^ 3) := by
  have h1 : p ∣ ω ^ 3 - 1 := by
    -- ω³ - 1 = (ω - 1)(ω² + ω + 1), and p ∣ (ω² + ω + 1), so p ∣ (ω³ - 1)
    have h1₁ : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [h1₁]
    -- If p ∣ d then p ∣ k * d for any k
    exact dvd_mul_of_dvd_right hw _

  have h2 : p ∣ (ω * (q * M + r)) ^ 3 - (q * c + r) ^ 3 := by
    -- Key identity: (ω·A)³ - B³ = (ω³ - 1)·A³ + (A³ - B³) where A = qM + r, B = qc + r
    have h2₁ : (ω * (q * M + r)) ^ 3 - (q * c + r) ^ 3 =
        (ω ^ 3 - 1) * (q * M + r) ^ 3 + ((q * M + r) ^ 3 - (q * c + r) ^ 3) := by
      ring
    rw [h2₁]
    -- p divides both summands:
    --   (a) p ∣ (ω³ - 1) by h1, hence p ∣ (ω³ - 1)·(qM + r)³
    --   (b) (qM + r) - (qc + r) = q(M - c) = q·p, so p ∣ ((qM+r)³ - (qc+r)³)
    have h2₂ : p ∣ (ω ^ 3 - 1) * (q * M + r) ^ 3 := by
      exact dvd_mul_of_dvd_left h1 _
    have h2₃ : p ∣ (q * M + r) ^ 3 - (q * c + r) ^ 3 := by
      have h2₃₁ : (q * M + r) - (q * c + r) = q * (M - c) := by ring
      have h2₃₂ : (q * M + r) - (q * c + r) = q * p := by
        calc
          (q * M + r) - (q * c + r) = q * (M - c) := by ring
          _ = q * p := by rw [hp]
      -- A³ - B³ = (A - B)(A² + AB + B²), and p ∣ (A - B), so p ∣ (A³ - B³)
      have h2₃₃ : (q * M + r) ^ 3 - (q * c + r) ^ 3 =
          ((q * M + r) - (q * c + r)) * ((q * M + r) ^ 2 + (q * M + r) * (q * c + r) + (q * c + r) ^ 2) := by
        ring
      rw [h2₃₃]
      have h2₃₄ : p ∣ ((q * M + r) - (q * c + r)) := by
        rw [h2₃₂]
        exact dvd_mul_of_dvd_right (by simp [hp]) _
      exact dvd_mul_of_dvd_left h2₃₄ _
    -- Sum of two multiples of p is a multiple of p
    exact dvd_add h2₂ h2₃

  exact ⟨h1, h2⟩
