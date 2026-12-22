import Mathlib.Tactic

/-!
# Heun Method, Midpoint RK2, Leapfrog/Symplectic Euler, Boole Rule, and Wiener Filter

Five ODE-integration, quadrature, and optimal-filtering theorems:
1. Heun's method (explicit RK2) matches exact exp(h) Taylor series through O(h^2).
2. Explicit midpoint RK2 matches exact exp(h) Taylor series through O(h^2).
3. Symplectic Euler linear-oscillator step preserves modified determinant = 1 exactly.
4. Boole's 5-point quadrature rule integrates every quartic polynomial over [-2h, 2h] exactly.
5. Scalar Wiener filter optimal gain minimizes MSE with residual variance S*N/(S+N).
-/

namespace J0HeunMidpointLeapfrogBooleWiener

/-- Heun's predictor-corrector RK2 matches exp(h) = 1 + h + h^2/2 + ... through degree 2. -/
theorem heun_rk2_order_two {K : Type*} [Field K] [CharZero K] (y h : K) :
    let k1 := y
    let k2 := y + h * k1
    y + (h / 2) * (k1 + k2) = y * (1 + h + h ^ 2 / 2) := by
  dsimp only
  ring

/-- Explicit midpoint RK2 method matches exact exponential Taylor expansion through degree 2. -/
theorem midpoint_rk2_order_two {K : Type*} [Field K] [CharZero K] (y h : K) :
    y + h * (y + (h / 2) * y) = y * (1 + h + h ^ 2 / 2) := by
  ring

/-- Symplectic Euler matrix [[1, h], [-h, 1 - h^2]] for harmonic oscillator has exact det = 1. -/
theorem symplectic_euler_area_preserving {K : Type*} [CommRing K] (h : K) :
    Matrix.det (!![1, h; -h, 1 - h ^ 2] : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Boole's rule integrates every degree-4 polynomial over [-2h, 2h] with zero error. -/
theorem boole_rule_exact_quartic {K : Type*} [Field K] [CharZero K] (a b c d e h : K) :
    let p (x : K) := a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4
    let exact := 4 * a * h + 16 * c * h ^ 3 / 3 + 64 * e * h ^ 5 / 5
    (2 * h / 45) * (7 * p (-2 * h) + 32 * p (-h) + 12 * p 0 + 32 * p h + 7 * p (2 * h)) = exact := by
  dsimp only
  ring

/-- Scalar Wiener filter H = S/(S+N) achieves exact minimum MSE S*N/(S+N). -/
theorem wiener_filter_min_mse {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S N H : K) (hS : 0 ≤ S) (hN : 0 ≤ N) (hsum : 0 < S + N) :
    let Hopt := S / (S + N)
    let mse (h : K) := (1 - h) ^ 2 * S + h ^ 2 * N
    mse H - mse Hopt = (S + N) * (H - Hopt) ^ 2 ∧ mse Hopt ≤ mse H := by
  dsimp only
  have hid : (1 - H) ^ 2 * S + H ^ 2 * N -
      ((1 - S / (S + N)) ^ 2 * S + (S / (S + N)) ^ 2 * N) =
      (S + N) * (H - S / (S + N)) ^ 2 := by
    field_simp [hsum.ne']
    ring
  exact ⟨hid, by nlinarith [sq_nonneg (H - S / (S + N))]⟩

end J0HeunMidpointLeapfrogBooleWiener
