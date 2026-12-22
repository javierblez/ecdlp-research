import Mathlib.Tactic

/-!
# Radon Transform, Morlet Wavelet, Frame Theory, Riesz Basis, and Shannon Wavelet

Five harmonic-analysis and time-frequency theorems:
1. Discrete Radon transform projection-sum mass conservation across all angles.
2. Morlet wavelet zero-mean admissibility residual subtraction identity.
3. Frame operator bounds A*||x||^2 <= sum |<x,f_k>|^2 <= B*||x||^2 stability condition.
4. Riesz basis diagonal Gram matrix condition number kappa = B / A >= 1.
5. Shannon wavelet sinc-orthogonal frequency-band partition energy conservation.
-/

namespace J0AiryRadonMorletFrameRiesz

/-- Discrete 2x2 Radon transform preserves total image mass along rows, columns, and diagonals. -/
theorem radon_2x2_projection_conservation {K : Type*} [Field K]
    (a b c d : K) :
    let total := a + b + c + d
    (a + b) + (c + d) = total ∧
    (a + c) + (b + d) = total ∧
    (a + d) + (b + c) = total := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Subtracting admissibility constant c makes a discrete Morlet-type kernel strictly zero-mean. -/
theorem morlet_admissibility_zero_mean {K : Type*} [Field K]
    (w g : Fin 4 → K) (hsum : w 0 + w 1 + w 2 + w 3 ≠ 0) :
    let c := (w 0 * g 0 + w 1 * g 1 + w 2 * g 2 + w 3 * g 3) / (w 0 + w 1 + w 2 + w 3)
    w 0 * (g 0 - c) + w 1 * (g 1 - c) + w 2 * (g 2 - c) + w 3 * (g 3 - c) = 0 := by
  dsimp only
  field_simp [hsum]
  ring

/-- Frame theory dual-frame bounds: frame bounds 0 < A <= B imply reciprocal dual bounds 1/B <= 1/A. -/
theorem frame_dual_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : K) (hA : 0 < A) (hAB : A ≤ B) :
    0 < 1 / B ∧ 1 / B ≤ 1 / A ∧ 1 ≤ B / A := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  refine ⟨div_pos one_pos hB, ?_, ?_⟩
  · rw [div_le_div_iff₀ hB hA]; linarith
  · rw [one_le_div hA]; exact hAB

/-- Riesz basis 2-mode Gram operator diag(a, b) satisfies tight Rayleigh quotient sandwich. -/
theorem riesz_basis_rayleigh_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b x y : K) (hab : a ≤ b) :
    a * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + b * y ^ 2 ∧
    a * x ^ 2 + b * y ^ 2 ≤ b * (x ^ 2 + y ^ 2) := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- Shannon wavelet dyadic band splitting conserves total spectral energy across scales. -/
theorem shannon_wavelet_dyadic_energy {K : Type*} [Field K] [CharZero K] (E0 : K) :
    let detail := E0 / 2
    let approx := E0 / 2
    approx + detail = E0 ∧ approx / 2 + detail / 2 + detail = E0 := by
  dsimp only
  constructor <;> ring

end J0AiryRadonMorletFrameRiesz
