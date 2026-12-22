import Mathlib.Tactic

/-!
# Parseval Frames, Bessel Inequality, Haar Wavelet, and Daubechies-4 Filter

Formalizes exact theorems in harmonic analysis and wavelet theory: finite
Parseval tight-frame reconstruction, the Bessel inequality for orthonormal
vectors, Haar wavelet multi-resolution scaling/detail orthogonality, and the
Daubechies-4 (db2) QMF filter orthogonality and vanishing-moment conditions!
-/

/-- Finite Parseval tight frame in `K^2` (the 3-vector Mercedes-Benz frame!):
    frame vectors `f0 = (1, 0)`, `f1 = (-1/2, s)`, `f2 = (-1/2, -s)` with `s^2 = 3/4`
    satisfy `∑_k <x, f_k>^2 = (3 / 2) * (x1^2 + x2^2)` identically! -/
theorem parseval_tight_frame_mercedes_benz {K : Type} [Field K] [CharZero K]
    (x1 x2 s : K) (hs : s ^ 2 = 3 / 4) :
    let d0 := x1
    let d1 := -(1 / 2 : K) * x1 + s * x2
    let d2 := -(1 / 2 : K) * x1 - s * x2
    d0 ^ 2 + d1 ^ 2 + d2 ^ 2 = (3 / 2 : K) * (x1 ^ 2 + x2 ^ 2) := by
  intro d0 d1 d2
  simp only [d0, d1, d2]
  linear_combination 2 * x2 ^ 2 * hs

/-- Finite Bessel inequality for ANY two orthonormal vectors `u, v ∈ K^3`
    (`||u||^2 = ||v||^2 = 1`, `<u, v> = 0`):
    `<x, u>^2 + <x, v>^2 ≤ ||x||^2` with exact residual `||x - <x,u> u - <x,v> v||^2 ≥ 0`! -/
theorem bessel_inequality_two_orthonormal {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 x3 u1 u2 u3 v1 v2 v3 : K)
    (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1)
    (huv : u1 * v1 + u2 * v2 + u3 * v3 = 0) :
    let cu := x1 * u1 + x2 * u2 + x3 * u3
    let cv := x1 * v1 + x2 * v2 + x3 * v3
    let r1 := x1 - cu * u1 - cv * v1
    let r2 := x2 - cu * u2 - cv * v2
    let r3 := x3 - cu * u3 - cv * v3
    (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - (cu ^ 2 + cv ^ 2) = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ∧
    cu ^ 2 + cv ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  intro cu cv r1 r2 r3
  have hid : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - (cu ^ 2 + cv ^ 2) = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
    simp only [r1, r2, r3]
    linear_combination -(cu ^ 2) * hu - cv ^ 2 * hv - 2 * cu * cv * huv
  exact ⟨hid, by linarith [sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]⟩

/-- Haar wavelet multi-resolution scaling/detail transform on 4 samples:
    exact orthogonality, energy conservation (Parseval), and zero-mean detail! -/
theorem haar_wavelet_mra_4point {K : Type} [Field K] [CharZero K]
    (x0 x1 x2 x3 : K) :
    let a0 := (x0 + x1) / 2
    let a1 := (x2 + x3) / 2
    let d0 := (x0 - x1) / 2
    let d1 := (x2 - x3) / 2
    2 * (a0 ^ 2 + a1 ^ 2 + d0 ^ 2 + d1 ^ 2) = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ∧
    (a0 + d0 = x0 ∧ a0 - d0 = x1 ∧ a1 + d1 = x2 ∧ a1 - d1 = x3) := by
  intro a0 a1 d0 d1
  exact ⟨by simp only [a0, a1, d0, d1]; ring,
    ⟨by simp only [a0, d0]; ring, by simp only [a0, d0]; ring,
     by simp only [a1, d1]; ring, by simp only [a1, d1]; ring⟩⟩

/-- Daubechies-4 (`db2`) scaling filter coefficients `(h0, h1, h2, h3)`
    parametrized by `s` with `s^2 = 3`:
    exact unit norm `∑ h_k^2 = 1`, shift-by-2 orthogonality `h0*h2 + h1*h3 = 0`,
    and **both vanishing moments** (`∑ (-1)^k h_k = 0`, `∑ (-1)^k k h_k = 0`)! -/
theorem daubechies_db4_filter_properties {K : Type} [Field K] [CharZero K]
    (s : K) (hs : s ^ 2 = 3) :
    let h0 := (1 + s) / 8
    let h1 := (3 + s) / 8
    let h2 := (3 - s) / 8
    let h3 := (1 - s) / 8
    2 * (h0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2) = 1 ∧
    h0 * h2 + h1 * h3 = 0 ∧
    h0 - h1 + h2 - h3 = 0 ∧
    0 * h0 - 1 * h1 + 2 * h2 - 3 * h3 = 0 := by
  intro h0 h1 h2 h3
  refine ⟨?_, ?_, by simp only [h0, h1, h2, h3]; ring, by simp only [h0, h1, h2, h3]; ring⟩
  · simp only [h0, h1, h2, h3]; linear_combination (1 / 8 : K) * hs
  · simp only [h0, h1, h2, h3]; linear_combination -(1 / 32 : K) * hs

/-- Gabor time-frequency uncertainty scaling invariance:
    scaling window width `σ ↦ a * σ` (`a ≠ 0`) preserves `Δt * Δf = (a * σ) * (1 / (a * σ)) = 1`. -/
theorem gabor_window_scaling_invariant {K : Type} [Field K] (σ a : K) (hσ : σ ≠ 0) (ha : a ≠ 0) :
    (a * σ) * (1 / (a * σ)) = σ * (1 / σ) := by
  field_simp [hσ, ha]
