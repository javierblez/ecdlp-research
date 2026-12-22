import Mathlib.Tactic

/-!
# Parseval Tight Frames, Bessel Inequality, Haar MRA, and Daubechies-4 Wavelets

Five harmonic-analysis and wavelet-theory theorems:
1. Mercedes-Benz 3-vector Parseval tight frame in K^2 with frame bound 3/2.
2. Bessel inequality for two orthonormal vectors in K^3.
3. 4-point Haar multiresolution analysis energy conservation.
4. Daubechies-4 scaling/wavelet filter normalization, shift-2 orthogonality, and vanishing moments.
5. Daubechies-4 Strang-Fix order-2 sum condition h0 + h2 = h1 + h3.
-/

namespace ParsevalFrameBesselHaarDaubechies

/-- Mercedes-Benz 3-vector frame forms a tight Parseval frame in K^2 with bound 3/2. -/
theorem mercedes_benz_parseval_frame {K : Type*} [Field K] [CharZero K]
    (s x y : K) (hs : s ^ 2 = 3) :
    (1 * x + 0 * y) ^ 2 +
      ((-1 / 2) * x + (s / 2) * y) ^ 2 +
      ((-1 / 2) * x + (-s / 2) * y) ^ 2 =
    (3 / 2) * (x ^ 2 + y ^ 2) := by
  linear_combination (y ^ 2 / 2) * hs

/-- Bessel inequality for two orthonormal vectors in K^3 via projection residual norm. -/
theorem bessel_inequality_two_orthonormal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 x3 u1 u2 u3 v1 v2 v3 : K)
    (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1)
    (huv : u1 * v1 + u2 * v2 + u3 * v3 = 0) :
    let cu := x1 * u1 + x2 * u2 + x3 * u3
    let cv := x1 * v1 + x2 * v2 + x3 * v3
    cu ^ 2 + cv ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  dsimp only
  set cu := x1 * u1 + x2 * u2 + x3 * u3
  set cv := x1 * v1 + x2 * v2 + x3 * v3
  have hres : 0 ≤ (x1 - cu * u1 - cv * v1) ^ 2 + (x2 - cu * u2 - cv * v2) ^ 2 +
      (x3 - cu * u3 - cv * v3) ^ 2 := by positivity
  have hexp : (x1 - cu * u1 - cv * v1) ^ 2 + (x2 - cu * u2 - cv * v2) ^ 2 +
      (x3 - cu * u3 - cv * v3) ^ 2 =
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - (cu ^ 2 + cv ^ 2) := by
    linear_combination cu ^ 2 * hu + cv ^ 2 * hv + 2 * cu * cv * huv
  linarith

/-- 4-point Haar transform conserves L^2 energy between signal and (approx, detail) subbands. -/
theorem haar_4pt_energy_conservation {K : Type*} [Field K] [CharZero K]
    (r a0 a1 a2 a3 : K) (hr : r ^ 2 = 1 / 2) :
    (r * (a0 + a1)) ^ 2 + (r * (a0 - a1)) ^ 2 +
      (r * (a2 + a3)) ^ 2 + (r * (a2 - a3)) ^ 2 =
    a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  linear_combination (2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) * hr

/-- Daubechies-4 filters: unit norm, shift-2 orthogonality, and vanishing 0th/1st moments. -/
theorem daubechies_d4_orthog_and_vanishing {K : Type*} [Field K] [CharZero K]
    (s r : K) (hs : s ^ 2 = 3) (hr : r ^ 2 = 2) :
    let d := 4 * r
    let h0 := (1 + s) / d
    let h1 := (3 + s) / d
    let h2 := (3 - s) / d
    let h3 := (1 - s) / d
    let g0 := h3
    let g1 := -h2
    let g2 := h1
    let g3 := -h0
    h0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2 = 1 ∧
    h0 * h2 + h1 * h3 = 0 ∧
    g0 + g1 + g2 + g3 = 0 ∧
    0 * g0 + 1 * g1 + 2 * g2 + 3 * g3 = 0 := by
  dsimp only
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  have hd : 4 * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hd]
    linear_combination 4 * hs - 16 * hr
  · field_simp [hd]
    linear_combination -2 * hs
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring

/-- Daubechies-4 Strang-Fix order-2 condition: sum h_k = sqrt(2) and even/odd sums match. -/
theorem daubechies_d4_strang_fix {K : Type*} [Field K] [CharZero K]
    (s r : K) (hr : r ^ 2 = 2) :
    let d := 4 * r
    let h0 := (1 + s) / d
    let h1 := (3 + s) / d
    let h2 := (3 - s) / d
    let h3 := (1 - s) / d
    h0 + h1 + h2 + h3 = r ∧ h0 + h2 = h1 + h3 := by
  dsimp only
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  have hd : 4 * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  refine ⟨?_, ?_⟩
  · field_simp [hd]
    linear_combination -4 * hr
  · field_simp [hd]
    ring

end ParsevalFrameBesselHaarDaubechies
